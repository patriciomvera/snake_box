import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 8560136003903971360780) (lf 57349)) (node (lf 1269911) (lf 113260637044782) (lf 120959567364166) (lf 1269911)) (node (lf 12175328519692063694914) (lf 981883685282988060) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 1004411577950584844) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9739988966106397196292) (lf 3359063) (lf 6272640672762163413028) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 1008926176385433690) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810581) (lf 1116994970222805036) (lf 1810581) (lf 1810581)) (node (lf 16980549861) (lf 129757338239032) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 3539325) (lf 846767993437749286) (lf 12013707411)) (node (lf 31339772698647) (lf 102266661453840) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 1135030259721961518) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 8707529810309797806088) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88520954912905) (lf 819740897712562204) (lf 8560235103986494619698) (lf 88520954912905)) (node (lf 2105505) (lf 1134990677302935576) (lf 2105505) (lf 2105505)) (node (lf 15638241477) (lf 9150512912042392404040) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8560235080896750436360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3309875) (lf 115458116829196) (lf 1204363)) (node (lf 1319065) (lf 138551552344110) (lf 9003056054142271029322) (lf 1319065)) (node (lf 14832722061) (lf 8265042150715703230492) (lf 14832722061) (lf 14832722061)) (node (lf 131407344877774) (lf 1062972117538930708) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403029131) (lf 3473761) (lf 6936777502612443775012) (lf 10403029131)) (node (lf 59927477723149) (lf 1135043458626453624) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116066455) (lf 1117012562409111596) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 14966898758) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243008891927830532) (lf 12079882256) (lf 7231925411090868355114) (lf 1243008891927830532)) (node (lf 66524279136281) (lf 927843783054671888) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 981894682009878600) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 7231871349203642138632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 1116978477548199964) (lf 990902974870536248) (lf 12550627475)) (node (lf 1459221259480481796) (lf 7379535382582227583000) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1008919573745631310) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 8559955859918876213260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3309885) (lf 7453223277486374420500) (lf 9463472261)) (node (lf 1315106069256880132) (lf 900827140072210486) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 1116978477548830748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 1004411579695415334) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652997285959254020) (lf 3244397) (lf 9002857874867945439268) (lf 9887652997285959254020)) (node (lf 11289920813158002606098) (lf 85764994203664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711753881) (lf 136351522422830) (lf 16711753881) (lf 16711753881)) (node (lf 113643749955258445950943288) (lf 16375513183) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147925125) (lf 136352529055760) (lf 107763548586026) (lf 12147925125)) (node (lf 103916399583387) (lf 1135020364117164048) (lf 103916399583387) (lf 103916399583387)) (node (lf 843843) (lf 1135030263480287328) (lf 843843) (lf 843843)) (node (lf 1056879) (lf 846751500763332616) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 107214866432044) (lf 8560181066288524214332) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 9150566928849641881624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820872) (lf 1117012562409291866) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293461) (lf 6272640659568023879692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 7305793440084505690132) (lf 10134560903)) (node (lf 1368201) (lf 1135009371618508858) (lf 1368201) (lf 1368201)) (node (lf 12470512453668770955282) (lf 113261777895468) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 1099000916034355242) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 113259295359110) (lf 3342709) (lf 8117513238520078680100) (lf 113259295359110)) (node (lf 99517816152213) (lf 109955994976272) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 1008916274136809518) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 7748263089678137262088) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642887) (lf 981891931351760920) (lf 8560235099588448108586) (lf 14429642887)) (node (lf 11658900734477227884572) (lf 810733705034432536) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990851) (lf 8265042167208377647162) (lf 1990851) (lf 1990851)) (node (lf 1153058960071049438) (lf 9002893888271801679880) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8117414157133615939732) (lf 7516553251) (lf 8707755023276515573828) (lf 8117414157133615939732)) (node (lf 57729259986953) (lf 1134992876326191132) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 1004400582565707784) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 8707628891700623392780) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548869) (lf 3457325) (lf 107761535320076) (lf 548869)) (node (lf 1826967) (lf 123158389325870) (lf 8560280150977884684358) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 1135006072613863452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 1004423672578670604) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490004103) (lf 3490135) (lf 8707610890496253411364) (lf 13490004103)) (node (lf 128654337392778) (lf 1135026963804553306) (lf 128654337392778) (lf 128654337392778)) (node (lf 16443285653) (lf 109958679560236) (lf 16443285653) (lf 16443285653)) (node (lf 9298276040563618513076) (lf 14966816828) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013756563) (lf 3441023) (lf 8707709970787567370278) (lf 12013756563)) (node (lf 65424633258007) (lf 119858847760400) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980386013) (lf 837769598329110582) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 6936714436824497684488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720660063086346376) (lf 878304192388087836) (lf 990895278289027128) (lf 720660063086346376)) (node (lf 581699) (lf 981868287690653720) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 9150566955237920948296) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 8707854069482969071624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 134149814779916) (lf 7158066364012550996100)) (node (lf 303139) (lf 109964250480712) (lf 134154512400466) (lf 303139)) (node (lf 15906414733) (lf 8265069172313467502620) (lf 15906414733) (lf 15906414733)) (node (lf 1657386792662171752) (lf 122606552809508) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624270987) (lf 3162467) (lf 909817289648832548) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 98966247243792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 2040023) (lf 1135030259721961516) (lf 2040023) (lf 2040023)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 100066497314832) (lf 882798990016839722) (lf 99516339626131)) (node (lf 171531867463704) (lf 1116994970222805008) (lf 171531867463704) (lf 171531867463704)) (node (lf 1843297) (lf 981897980544761934) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 6567806576947399835656) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373275) (lf 1135014318951071772) (lf 15838576696) (lf 14698373275)) (node (lf 1876165) (lf 9150422813661565763608) (lf 1876165) (lf 1876165)) (node (lf 15638257831) (lf 1135020364117442638) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 6567779557548658819084) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 8707610881700160389140) (lf 10000375941)) (node (lf 1026919682161262724) (lf 107214598438966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405532684431) (lf 100059182383148) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 1004423674323501094) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3375473) (lf 8707745998485074772004) (lf 1171471)) (node (lf 133602945179827) (lf 900805692213133328) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978123) (lf 1008906378532012078) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 1099000918718709842) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 138551552344080) (lf 9002893906963499352106) (lf 1677910023)) (node (lf 846779546229620890) (lf 1008926169741606928) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 8265042165009354391606) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 103363220307976) (lf 974959) (lf 974959))) (node (node (lf 103914386186389) (lf 109964249595948) (lf 127555966140476) (lf 103914386186389)) (node (lf 127008023060679) (lf 9298167903037351002136) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016103) (lf 1135030259722092640) (lf 16712016103) (lf 16712016103)) (node (lf 3522841) (lf 7231871351402665394188) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 8117450179329202356244) (lf 13355835527)) (node (lf 1908901) (lf 1008916280780783688) (lf 1908901) (lf 1908901)) (node (lf 14698569875) (lf 12080513068) (lf 14698569875) (lf 14698569875)) (node (lf 1675407239156768868) (lf 1004411580500721714) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1224996691971784716) (lf 3424633) (lf 8707854084876131860516) (lf 1224996691971784716)) (node (lf 134702859460773) (lf 7516553232) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057693) (lf 981897974504865838) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 9002641686692668473352) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 107212585173016) (lf 846774590507515954) (lf 13745439023113)) (node (lf 103916399665309) (lf 702645112269930520) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315726437) (lf 927843785336537146) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 8707754990291166740488) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 136350381572140) (lf 115461874925636) (lf 270363)) (node (lf 13490512069) (lf 900805692213280796) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 1004413776705437704) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 97865930522636) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 108861046964236) (lf 1106053)) (node (lf 2214830097) (lf 13087146030) (lf 120959835799626) (lf 2214830097)) (node (lf 15772377291) (lf 7379535384781250838556) (lf 15772377291) (lf 15772377291)) (node (lf 7584211051) (lf 747678908379611156) (lf 7584211051) (lf 7584211051))) (node (node (lf 900803497552822404) (lf 3178845) (lf 7231889378995314442276) (lf 900803497552822404)) (node (lf 24741897609229) (lf 1117015865977405536) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 1008919572671741996) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 13153894463) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 10939293740) (lf 108862791794726) (lf 1220629)) (node (lf 135801968418983) (lf 138550545711120) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810589) (lf 927843789899939898) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672658419772) (lf 90169080578056) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 963859940924637212) (lf 891820483057057848) (lf 6107144219)) (node (lf 1630403) (lf 1134990677302951960) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9298167929425630068808) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3326265) (lf 8560280119092047478796) (lf 2483101701)) (node (lf 1351843) (lf 123158390014048) (lf 129757942218856) (lf 1351843)) (node (lf 129755929673868) (lf 8265105201110486532124) (lf 129755929673868) (lf 129755929673868)) (node (lf 1990771) (lf 14966620196) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 1044925280483213348) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 927825091356721168) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430052505) (lf 100067638165550) (lf 14430052505) (lf 14430052505)) (node (lf 2039929) (lf 14966997074) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 109964249595920) (lf 7231970447087142141994) (lf 99516339658901)) (node (lf 32439015923739) (lf 1008916274136809488) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 1008923976355545174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104127525053) (lf 93467615510536) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025429) (lf 13086605356) (lf 1099008059235991608) (lf 33537051025429)) (node (lf 56630687899719) (lf 9298059816646293913624) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 1008923971792142422) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 7305649320498383061004) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 7231925398996240449556) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 927843788759089210) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998018190) (lf 117653515911212) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 1004410480452206634) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 3482023) (lf 8707755005684329529380) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 1008892084880637968) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825607806998102042) (lf 981886979388424238) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018101) (lf 6051162634893771505672) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838921751) (lf 83565836787736) (lf 8707755008982864412714) (lf 5838921751)) (node (lf 1126002723126591642) (lf 123152819290128) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876131) (lf 963870383332311094) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 8707709954294892953608) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 117653516083244) (lf 8560280145480326545468) (lf 103914654638229)) (node (lf 8486466157489772093634) (lf 85764994334748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016073) (lf 1004379691844468744) (lf 16712016073) (lf 16712016073)) (node (lf 3490077) (lf 9002758782482003574796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 8560181044298291658772) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 963870381587218476) (lf 1810643) (lf 1810643)) (node (lf 16980549875) (lf 1099000916571226162) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 3187075) (lf 6567806593440074252326) (lf 1543675923)) (node (lf 1098981675319574692) (lf 100059182383120) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1567320846489067548) (lf 1135020364117164078) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846315707) (lf 6936642379230459625480) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 85764860043292) (lf 8560172053591711318066) (lf 31337759285257)) (node (lf 16980091037) (lf 98966247407640) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 1008908578629353530) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 8117477194329896861704) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 138551552344108) (lf 134153572876356) (lf 188431)) (node (lf 13490512009) (lf 85769423536156) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 1062972116733624328) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 882782497342423052) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 7748542315054057996300) (lf 1597573)) (node (lf 6509830161) (lf 136352529055790) (lf 8117513259410799607882) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 9297996768450533867548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1004410478975811604) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3318163) (lf 8117333094534983532580) (lf 5033271307)) (node (lf 59926403964941) (lf 136352529055856) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134471) (lf 1008923970718318636) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 1004423676336767044) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 10939105296) (lf 129753513033766) (lf 10182728842672787832836)) (node (lf 135252212596902) (lf 1008906378532012048) (lf 135252212596902) (lf 135252212596902)) (node (lf 794719) (lf 102266661896250) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 8707601867903835865096) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 1008895937198424092) (lf 1044942872669356088) (lf 10537361555)) (node (lf 1459221259681833026) (lf 1008905282778824728) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047274535) (lf 8265105228598277226574) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 7453151215494289850380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 9003056020057410568204) (lf 4630618117)) (node (lf 1351717) (lf 13087703152) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 9150566931048665137180) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 1004400584578973734) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 3260777) (lf 103365099356196) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 83570400100368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2040009) (lf 117659824472110) (lf 2040009) (lf 2040009)) (node (lf 70926621122665) (lf 15570108511) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147957909) (lf 123156241842192) (lf 8560136020396645777450) (lf 12147957909)) (node (lf 94905178124558541550600218) (lf 981897974504865808) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 119858847940698) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 7305712368694143107080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569877) (lf 13087703084) (lf 8560172059089269456956) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 9298086838244058185752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 1135024762163953750) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 8117306059743079727116) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 990873288056438804) (lf 2617319431)) (node (lf 1035927981061849222) (lf 1008913531397734458) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63227757748243) (lf 138546786975788) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 14966669354) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 3195253) (lf 120957285662756) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 3087368208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 1135009369000722478) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 6936606350433440595976) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 89620398587928) (lf 120957688315946) (lf 14429659287)) (node (lf 68723570860061) (lf 138546787516432) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 9298167919530025418806) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 7748515291257270468616) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 123151745122339) (lf 9003074060844199149628) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 981870486713892892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 747672311309844488) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 7231889365801174908940) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271621) (lf 3227987) (lf 127553281785876) (lf 13745036271621)) (node (lf 58827831894059) (lf 981902379597906006) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443400389) (lf 1135007169977434156) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 122609103093816) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570256915) (lf 3416479) (lf 7305676356389798494246) (lf 5570256915)) (node (lf 1098981675319459988) (lf 7516569616) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709890977949) (lf 1117012562409111598) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 81372987424776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 89620667023388) (lf 120958225186866) (lf 10330428900450345598984)) (node (lf 516151) (lf 981868287690637336) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1135009369001164858) (lf 7852564517) (lf 7852564517)) (node (lf 2105569) (lf 120955406614536) (lf 2105569) (lf 2105569))) (node (node (lf 1319067) (lf 107214597963822) (lf 9003056050843736145988) (lf 1319067)) (node (lf 1044945627757707400) (lf 837768497206870044) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712109) (lf 1004400582834143244) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162411) (lf 1044912086343680012) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 8707709956493916209164) (lf 90117)) (node (lf 1269903) (lf 117658683621422) (lf 127556637229126) (lf 1269903)) (node (lf 12175256455500754599946) (lf 1008905283047260188) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110016824881924623630630956) (lf 9396019212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9740205138888510980100) (lf 3408215) (lf 6936723459416915230756) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 119857707090010) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 2007237) (lf 927851479636181036) (lf 2007237) (lf 2007237)) (node (lf 139104664461493) (lf 134155384815672) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 3359103) (lf 11140530214) (lf 14161191059)) (node (lf 65424767508519) (lf 109963242962960) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853149) (lf 136347495825454) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558125) (lf 6125057697579801018376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805780629) (lf 819740898585133084) (lf 882808885621522488) (lf 10805780629)) (node (lf 17181409440) (lf 98966247424024) (lf 17181409440) (lf 17181409440)) (node (lf 15638241445) (lf 963880278936961096) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 8707809033486695284744) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3424567) (lf 120955675049996) (lf 1335435)) (node (lf 15100813465) (lf 100067639058486) (lf 120960372670546) (lf 15100813465)) (node (lf 15906463885) (lf 900805694897848348) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946281) (lf 1099000914557960212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 3490145) (lf 97867541135396) (lf 11476770955)) (node (lf 11068316684945203691532) (lf 702645106632753168) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798001593970114710) (lf 1135026961187029036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 1004418178912763974) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657363) (lf 12080930832) (lf 7305712387385840779306) (lf 86321931657363)) (node (lf 171527639580696) (lf 981886979388424208) (lf 171527639580696) (lf 171527639580696)) (node (lf 1827035) (lf 1008916279774150728) (lf 1827035) (lf 1827035)) (node (lf 141304224719037) (lf 91268592222216) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 1116978477548462108) (lf 14093533240) (lf 14698111123)) (node (lf 1646789) (lf 7600896311467144855576) (lf 1646789) (lf 1646789)) (node (lf 16040927463) (lf 9150593980134220103758) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 8707529812508821061644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 90169885884436) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 963877534855512118) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532717255) (lf 1134992876326748188) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 11140849702) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 3260781) (lf 107763145932836) (lf 10537246859)) (node (lf 11289920815357025861650) (lf 98966515712016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1117015867253129368) (lf 138550545711150) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 16376389748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6641530511650192507012) (lf 138546786885648) (lf 8117450191423830261802) (lf 6641530511650192507012)) (node (lf 138001394393259) (lf 981902372551442448) (lf 138001394393259) (lf 138001394393259)) (node (lf 843811) (lf 136351522422896) (lf 843811) (lf 843811)) (node (lf 1056831) (lf 9127264264) (lf 1056831) (lf 1056831))) (node (node (lf 85837127663781805736280076) (lf 109955994976291) (lf 111063291478076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 9298140881439586730008) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 1135026961187209306) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 6567788564747913576460) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 7453367392674450538516) (lf 11208302727)) (node (lf 1908903) (lf 1135014320964337722) (lf 1908903) (lf 1908903)) (node (lf 14698602707) (lf 117659824472108) (lf 14698602707) (lf 14698602707)) (node (lf 1675407239156768882) (lf 122607492333618) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9346855575561) (lf 3252619) (lf 8560235096289913225252) (lf 9346855575561)) (node (lf 134702322573477) (lf 117653515894800) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725987057755) (lf 109958679560238) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 8117197971152999383048) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 1008913529116033048) (lf 8707854088174666743850) (lf 14429905047)) (node (lf 12685107381) (lf 6862891440528599253016) (lf 12685107381) (lf 12685107381)) (node (lf 1990819) (lf 900822187572265018) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 108860778528776) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 10939662380) (lf 9002902928456405270596) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 98966515859484) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 122604673761288) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 9002776796880513089548) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3506477) (lf 8560172032700990390284) (lf 155655)) (node (lf 999887088542466190) (lf 7516569635) (lf 8707908146763358076998) (lf 999887088542466190)) (node (lf 14698537163) (lf 7896026204447548293148) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 1062972117002059788) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268778629) (lf 3539287) (lf 9002758795676143108132) (lf 10268778629)) (node (lf 1053944578863022218) (lf 1135026965952036954) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1098999269451923604) (lf 1117002666804314156) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 1004418178241675324) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 3473791) (lf 7305793449980110340134) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 123157382692880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 1008906384169500726) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 7231862342004387381256) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 900809546141335580) (lf 1044938474622779448) (lf 1269787)) (node (lf 614467) (lf 1008889885857529880) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 9298140907827865796680) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 9003001974662858768392) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3211577) (lf 8117513225325939146764) (lf 1089541)) (node (lf 319523) (lf 119858848358490) (lf 127558113624156) (lf 319523)) (node (lf 15906611341) (lf 927827292662120476) (lf 15906611341) (lf 15906611341)) (node (lf 1657395039200723052) (lf 1004410480049553444) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476885643) (lf 3195235) (lf 11006312484) (lf 11476885643)) (node (lf 11068532865973856010252) (lf 819738698689216528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761433) (lf 136347495825452) (lf 1761433) (lf 1761433)) (node (lf 16577781943) (lf 13556768842) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 107214597963792) (lf 11408965674) (lf 10537312403)) (node (lf 1531963) (lf 1135009369000722448) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922204) (lf 1008919578309034062) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139104664527069) (lf 6936741458422261956616) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 3087368227) (lf 16375513144) (lf 8043618171440365453450)) (node (lf 1613957) (lf 9297996766251510611992) (lf 1613957) (lf 1613957)) (node (lf 16040911047) (lf 9298276019115222040654) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 738667308461096972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 7231889370199221420052) (lf 11074117765)) (node (lf 1368103) (lf 1135007172595253302) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 102258474074156) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 1062972118746890278) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973579) (lf 3408241) (lf 9002893903664964468772) (lf 1140973579)) (node (lf 102816485367955) (lf 927827290380009488) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398212635) (lf 100063074762798) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130805) (lf 1099000919389798492) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691192343) (lf 702645107102547992) (lf 108863060230186) (lf 3691192343)) (node (lf 1126003273486450858) (lf 119854284357648) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 900819988549009462) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 7748479262460251439112) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186381) (lf 113260637044780) (lf 129754989428796) (lf 103914386186381)) (node (lf 127008023109831) (lf 1116976278525575192) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 9298276029010826690656) (lf 15638257865) (lf 15638257865)) (node (lf 3375389) (lf 91268860657676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 8560172037099036901396) (lf 11208417415)) (node (lf 15637717129) (lf 109958679560227) (lf 15637717129) (lf 15637717129)) (node (lf 133605361377491) (lf 136351522422828) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 11946156082) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784712) (lf 3449251) (lf 8707908128071660404772) (lf 1224996691971784712)) (node (lf 134702859460757) (lf 136347495268368) (lf 134702859460757) (lf 134702859460757)) (node (lf 1567320846489067610) (lf 1008919572671741998) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599003) (lf 6051198663690790535176) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301653) (lf 1134990677302861848) (lf 11945836594) (lf 31337759301653)) (node (lf 139100906021045) (lf 9150287705672744402968) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852597349) (lf 8265123232001670463546) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 9002902895471056437256) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 136347495456812) (lf 120959433146436) (lf 270359)) (node (lf 128106595147973) (lf 927827290380156956) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 9127583752) (lf 16040943787) (lf 16040943787)) (node (lf 3326245) (lf 8560090967907697573900) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 8560181039900245147660) (lf 1138821)) (node (lf 6509830173) (lf 136347495284771) (lf 127556905664586) (lf 6509830173)) (node (lf 14698504331) (lf 8264979100320919928860) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 1004393986301149204) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 3244381) (lf 7305676355290286866468) (lf 1138699)) (node (lf 59926403964965) (lf 1135030259721961507) (lf 59926403964965) (lf 59926403964965)) (node (lf 12617996332616565440534) (lf 113257214492716) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147447) (lf 13154115652) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496403) (lf 107212584452112) (lf 111061815083046) (lf 15944596496403)) (node (lf 135801968418967) (lf 900819985864507408) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353181) (lf 963872586918969402) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 7748371176069194350600) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959644179) (lf 963877533110681628) (lf 909834881834975288) (lf 3959644179)) (node (lf 1663171) (lf 819754098428919832) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1117002666804641864) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 6124985642184786214924) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8707854071681992327180) (lf 4630585349)) (node (lf 1368227) (lf 12080513059) (lf 134155988795496) (lf 1368227)) (node (lf 129757137682572) (lf 963856089681149980) (lf 129757137682572) (lf 129757137682572)) (node (lf 7986913395) (lf 1004418176631062564) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 3342691) (lf 1062939679261130788) (lf 1155085)) (node (lf 61026049777679) (lf 963853888912556048) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843401) (lf 102266661453870) (lf 1843401) (lf 1843401)) (node (lf 66528440393833) (lf 14764703807) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537345173) (lf 113260637044752) (lf 7305757423382114566186) (lf 10537345173)) (node (lf 67623924949035) (lf 109958679560208) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585337444088922144) (lf 117659824685142) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872513900345131228) (lf 8560054936911655288840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143888187405) (lf 12079956003) (lf 7305793462074738245692) (lf 18143888187405)) (node (lf 47833655336967) (lf 8265069170114444247064) (lf 47833655336967) (lf 47833655336967)) (node (lf 15503777959) (lf 9150593984532266614870) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 7453223273088327909388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 97866467393556) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 981886984287633466) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 123151745138732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1004411579963850794) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 3506545) (lf 9002902910864219226148) (lf 3154239499)) (node (lf 8929061901273753084066) (lf 85769423388688) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139083) (lf 1008908577555300398) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114409) (lf 6124949611188743929864) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893331) (lf 89620398571544) (lf 9002902914162754109482) (lf 10268893331)) (node (lf 1548349) (lf 1117015860944044048) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 8265123229802647207990) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 117660831105068) (lf 8707854098070271393852) (lf 103914654638221)) (node (lf 7896134315035445444742) (lf 98966515843100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 666607518017028104) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522845) (lf 6567806579146423091212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3539279) (lf 111060607123476) (lf 1122313)) (node (lf 32438747504683) (lf 1008919579315667022) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728709) (lf 1008906378532012076) (lf 1728709) (lf 1728709)) (node (lf 139104664576181) (lf 122608163455032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1812111379) (lf 3219847) (lf 765703199876530214) (lf 1812111379)) (node (lf 1098981675319574676) (lf 102258474074128) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101305051) (lf 1008923970718318638) (lf 15101305051) (lf 15101305051)) (node (lf 16846250203) (lf 7231790284410349322248) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188937) (lf 89620667007004) (lf 108863597101106) (lf 31338296188937)) (node (lf 139100905971869) (lf 819738698689380376) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693637) (lf 9150593969139103825978) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 8707773004689676255240) (lf 17249050849) (lf 17249050849))) (node (node (lf 516111) (lf 12080930862) (lf 8707809066472044118084) (lf 516111)) (node (lf 15638012101) (lf 1116978477548290076) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 1099000913752653832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260711) (lf 9395699724) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 8117477196528920117260) (lf 1138823)) (node (lf 10805813401) (lf 138546786975779) (lf 9002956974950468698186) (lf 10805813401)) (node (lf 15906463941) (lf 7600959364060951412764) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 1004411578487455764) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3375457) (lf 8560054952304818077732) (lf 2885902347)) (node (lf 33538124849165) (lf 138549404860528) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650899) (lf 117655261069356) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 1062972120760156228) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891927830546) (lf 13086588944) (lf 134151559610406) (lf 1243008891927830546)) (node (lf 135252212596886) (lf 100063074762768) (lf 135252212596886) (lf 135252212596886)) (node (lf 778331) (lf 1116994974249844794) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 9002749773083725561864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361547) (lf 1008913529384468508) (lf 13288128568) (lf 10537361547)) (node (lf 1459205866317692932) (lf 98966247964696) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7449927751) (lf 8265123242996786741326) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 81373255860236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 9003074034455920082956) (lf 2483200005)) (node (lf 1315075282931302404) (lf 138550546030716) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 61028197556295) (lf 1008892085954936860) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 122606687027238) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740152582149) (lf 3309929) (lf 8117414159328276348964) (lf 24740152582149)) (node (lf 11142328850567594819598) (lf 1116976278524854288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1646745) (lf 119858847760430) (lf 1646745) (lf 1646745)) (node (lf 70926621122617) (lf 15571083368) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 99516339626117) (lf 123158389325840) (lf 8707709972986590625834) (lf 99516339626117)) (node (lf 94905178124557991190806554) (lf 1008919572671741968) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942181) (lf 1135026964945403994) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 97865662087176) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569869) (lf 100066497314860) (lf 8707746011679214305340) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 8265105198911463276568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1008926170815397978) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195157) (lf 8560027917512914272268) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3490121) (lf 7231970434992514236436) (lf 4764803079)) (node (lf 1368229) (lf 102265521045562) (lf 1368229) (lf 1368229)) (node (lf 12470512453668972421186) (lf 100067638165548) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 1004418177033715754) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 3228021) (lf 127554355527716) (lf 5301985295)) (node (lf 103915996995749) (lf 12079955984) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956933029675162) (lf 927851479636181038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 7231754255613330292744) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 107212584632344) (lf 127554758180906) (lf 12282159251)) (node (lf 68723570745373) (lf 1135043453861691408) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 1116992771199991862) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 8117450172732132589576) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 123156241842220) (lf 108864805060676) (lf 121508719730829)) (node (lf 1646665) (lf 1008892084880769052) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1004393985495842824) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 7305676342096147333132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133315338245) (lf 3277139) (lf 129752305074196) (lf 40133315338245)) (node (lf 90067113590792198824411146) (lf 1008923977362178134) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14161584277) (lf 900822184887795756) (lf 14161584277) (lf 14161584277)) (node (lf 139104933028021) (lf 778296) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570453523) (lf 3441021) (lf 93469628776486) (lf 5570453523)) (node (lf 1499191) (lf 136347495284752) (lf 1499191) (lf 1499191)) (node (lf 1810651) (lf 1135026961187029038) (lf 1810651) (lf 1810651)) (node (lf 2072701) (lf 7748299118475156291592) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 107212853067804) (lf 127555295051826) (lf 84122774184073)) (node (lf 516143) (lf 1008889885857513496) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 9298276008120105762874) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 127552476479496) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 102265520603182) (lf 9003074065242245660740) (lf 1319063)) (node (lf 1663051) (lf 900818891990171676) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 122604942196748) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195179) (lf 1062926485121597452) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 9002857861673805905932) (lf 155653)) (node (lf 1826971) (lf 119859854393390) (lf 129755660517446) (lf 1826971)) (node (lf 12175328513094792527882) (lf 98966516400156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429734148749317144620) (lf 14966423564) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9740205143286557491204) (lf 3424599) (lf 91270471270436) (lf 9740205143286557491204)) (node (lf 102266058326154) (lf 119859854573658) (lf 102266058326154) (lf 102266058326154)) (node (lf 1613973) (lf 963880277192015916) (lf 1613973) (lf 1613973)) (node (lf 16980549813) (lf 1004411581171810364) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 3383707) (lf 7231970444888118886438) (lf 12013723795)) (node (lf 30239992635415) (lf 113261777895440) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 138546787516462) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492573) (lf 6272631650169745866760) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268876937) (lf 878301993364799516) (lf 12616958008) (lf 10268876937)) (node (lf 1597507) (lf 900803493190025240) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 8265123239698251857992) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 9002956938666584981512) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3506487) (lf 127552744914956) (lf 1597579)) (node (lf 1843361) (lf 102266662314042) (lf 127557442535506) (lf 1843361)) (node (lf 15906611397) (lf 9150485866255372320796) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323242088) (lf 1004393987374891044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 3514795) (lf 846766893926121508) (lf 13624254603)) (node (lf 11068532865973856059428) (lf 83565836697616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1843415) (lf 123152819290156) (lf 1843415) (lf 1843415)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190675) (lf 12080144400) (lf 97867943788586) (lf 99516071190675)) (node (lf 171531867463734) (lf 1008908577555300368) (lf 171531867463734) (lf 171531867463734)) (node (lf 1827031) (lf 109963243290696) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 7748380183268449107976) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 1116999920441557020) (lf 14764703800) (lf 12550627467)) (node (lf 15369576645) (lf 8264979098121896673304) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 9298167932724164952142) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 6125057699778824273932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 8117306064141126238228) (lf 11074084997)) (node (lf 12148056197) (lf 981891933365026870) (lf 12148056197) (lf 12148056197)) (node (lf 113813078204559) (lf 9298275991627431346204) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 14966636582) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 3342701) (lf 8117450188125295378468) (lf 10537246853)) (node (lf 102816619602099) (lf 819740897712504848) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 900819985864507438) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 1004423677276291154) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 138549404860432) (lf 8560172049193664806954) (lf 1237015)) (node (lf 102816351084699) (lf 1008923970718318608) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 138550545711216) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 7231970428395444469768) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 109962102112300) (lf 115461338054716) (lf 85837127663781805736230924)) (node (lf 127007486189767) (lf 1008889886931681304) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 9298276025712291807322) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424537) (lf 747674507715854348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 107762072190996) (lf 13355786375)) (node (lf 15637733513) (lf 963880284506996808) (lf 15637733513) (lf 15637733513)) (node (lf 16309215443) (lf 119858847760428) (lf 16309215443) (lf 16309215443)) (node (lf 1675405039932162148) (lf 1004406082942500914) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10035172900632860393480) (lf 3375481) (lf 8707809048879858073636) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 119852807585808) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555816989) (lf 1117002666804314158) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 8559919828922833928200) (lf 8255135803) (lf 8255135803))) (node (node (lf 7896026202252887867526) (lf 83570400190488) (lf 8707908131370195288106) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 8043483061248158040088) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 9150485882748046737466) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 7748524298456525225992) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414155484147122316) (lf 7516741676) (lf 111063828348996) (lf 8117414155484147122316)) (node (lf 1477237857281687620) (lf 819740897712652316) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16846266603) (lf 1004410478170505224) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 6936777489418304241676) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 8707745985290935238668) (lf 155659)) (node (lf 1318945) (lf 10939662382) (lf 9003056051943247773766) (lf 1318945)) (node (lf 15772278987) (lf 8264961085922410414108) (lf 15772278987) (lf 15772278987)) (node (lf 138554371817700) (lf 1099000914021089292) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13490004101) (lf 3359067) (lf 765702100364902436) (lf 13490004101)) (node (lf 1053944578863022218) (lf 123156241973344) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 1135017065582231596) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 1004411581708681284) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 3506559) (lf 107763280150566) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 12080513040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 100067638640694) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 7305649318299359805448) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1946378259) (lf 900827138327379996) (lf 1062952873400696888) (lf 1946378259)) (node (lf 680003) (lf 83570400280600) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1008916275210747976) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 8707908112678497615880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3277113) (lf 8560235083095773691916) (lf 872488965)) (node (lf 352291) (lf 119859855130714) (lf 129757136912476) (lf 352291)) (node (lf 129757137682628) (lf 9150512887853136592924) (lf 129757137682628) (lf 129757137682628)) (node (lf 1657395039200723048) (lf 1004411579561197604) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624369291) (lf 3228003) (lf 945846087204667428) (lf 13624369291)) (node (lf 25841409253391) (lf 837753097467133968) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101255881) (lf 138546787516460) (lf 15101255881) (lf 15101255881)) (node (lf 16577650871) (lf 14966931530) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 102265520603152) (lf 1062942977796014122) (lf 12147925139)) (node (lf 33539064487979) (lf 927851479636181008) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348640) (lf 113261778174030) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139104664527037) (lf 7231889363602151653384) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 10939121708) (lf 1062970465587003448) (lf 1286173)) (node (lf 1630279) (lf 8265042148516679974936) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8265123247394833252438) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 6936714439023520940044) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 7305676346494193844244) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1135014320695902262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 999912930287337614) (lf 109955994992684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 1099000915765919782) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973575) (lf 3441009) (lf 108862657576996) (lf 1140973575)) (node (lf 133603213615283) (lf 963856087935844368) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 900822184887795758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 1099008066416705644) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838675991) (lf 702645109250031640) (lf 7748524317148222898218) (lf 5838675991)) (node (lf 1126003273486450842) (lf 1117012562409111568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 8265069186607118663734) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 8117414143935113560072) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 113254932701228) (lf 134153036005436) (lf 121506572230797)) (node (lf 118211393151111) (lf 1134990677303492632) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016101) (lf 1135043453861691504) (lf 16712016101) (lf 16712016101)) (node (lf 3391773) (lf 8560036924712169029644) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 8707745989688981749780) (lf 13355901063)) (node (lf 1908873) (lf 109958679560259) (lf 1908873) (lf 1908873)) (node (lf 133605092909203) (lf 138550545711148) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 1004418177570586674) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971768328) (lf 3506553) (lf 9003056033251550101540) (lf 1224996691971768328)) (node (lf 134702322458773) (lf 138546786959376) (lf 134702322458773) (lf 134702322458773)) (node (lf 1567305453124927516) (lf 113257214492718) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980598971) (lf 6124985639985762959368) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759301641) (lf 1134996726496591896) (lf 7305793456577180106802) (lf 31337759301641)) (node (lf 12685058205) (lf 9297861658262689251352) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 981886980865081402) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 111059801817096) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 136352529055788) (lf 127556503011396) (lf 270351)) (node (lf 110514274869385) (lf 963856087935991836) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 14966390792) (lf 16846250187) (lf 16846250187)) (node (lf 3162407) (lf 8707664920497642422284) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 8707754992490189996044) (lf 1204357)) (node (lf 2214797329) (lf 136350381572142) (lf 129755928952906) (lf 2214797329)) (node (lf 129207314800843) (lf 837755300114546716) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1004400583371014164) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812045835) (lf 3277149) (lf 93469494558756) (lf 1812045835)) (node (lf 33538124898317) (lf 1135030262339436640) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248672278) (lf 1117005965339246636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896983) (lf 14966882372) (lf 7986896983) (lf 7986896983))) (node (node (lf 15944596496389) (lf 89620666875920) (lf 115459861659686) (lf 15944596496389)) (node (lf 135801968320663) (lf 927841584031383568) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353181) (lf 981886985428484154) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 8117306057544056471560) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644171) (lf 981874339434151964) (lf 13153894456) (lf 3959644171)) (node (lf 1728707) (lf 837768496938434584) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1135017065582559304) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 666609714423037964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 9003001976861882023948) (lf 1409392645)) (node (lf 1400995) (lf 12080930928) (lf 134156257230956) (lf 1400995)) (node (lf 1062970471896088716) (lf 8265123215508996046876) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255348851) (lf 1062972118612672548) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944059559947) (lf 3178857) (lf 1098968476816965668) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 981868287690473488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2040033) (lf 109963242962990) (lf 2040033) (lf 2040033)) (node (lf 66528440393785) (lf 14764728412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99516071190661) (lf 119857706909712) (lf 103365502009386) (lf 99516071190661)) (node (lf 94902964506261946789871642) (lf 1117002666804314128) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564941984) (lf 1135024765922148438) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131196) (lf 8707628889501600137224) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537050976269) (lf 12080930860) (lf 107764756545596) (lf 33537050976269)) (node (lf 47834057990151) (lf 927825093638864920) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 9298167937122211463254) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 90169349013516) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3211591) (lf 846758097833099284) (lf 1105927)) (node (lf 12282290311) (lf 981891933633462330) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 7516569644) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 11409023018) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 3539313) (lf 111061680865316) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 1116978477548142608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855819) (lf 102262098051118) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 6272523563778688778248) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893319) (lf 83567380365336) (lf 111062083518506) (lf 10268893319)) (node (lf 33539064438813) (lf 1135030259721961488) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 1008906379606097974) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 119857706909740) (lf 9003002003250161090620) (lf 121506840682637)) (node (lf 8486430125394151096454) (lf 819740897712635932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1004384089891045384) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 765688906225369100) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 115458653700116) (lf 13745036271623)) (node (lf 58827026571307) (lf 113260637323342) (lf 58827026571307) (lf 58827026571307)) (node (lf 2007251) (lf 100063074762796) (lf 2007251) (lf 2007251)) (node (lf 16443662517) (lf 122608700391480) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 3375485) (lf 6936741474914936373286) (lf 3422724115)) (node (lf 1098977826827436180) (lf 109955994992656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305051) (lf 1135024762163740718) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 7305577260705321746440) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330320810210796666888) (lf 85766403620892) (lf 8560181060790966075442) (lf 10330320810210796666888)) (node (lf 1135011022429913244) (lf 900803493190008856) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693605) (lf 9298167921729048674362) (lf 7315693605) (lf 7315693605)) (node (lf 2105597) (lf 9002920909869565952008) (lf 2105597) (lf 2105597))) (node (node (lf 778255) (lf 13087703086) (lf 8560280149878373056580) (lf 778255)) (node (lf 13490495625) (lf 1134992876326207516) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1004393985764278284) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 945832893065134092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 8560199054298754662412) (lf 1204359)) (node (lf 1319069) (lf 138549404860462) (lf 8560280153176907939914) (lf 1319069)) (node (lf 13624713357) (lf 7896107269240841109532) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 9932890132) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3408225) (lf 8707628904894762926116) (lf 5033517067)) (node (lf 59927477723173) (lf 138551552344176) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650887) (lf 1008926169741606956) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 1099000917779185732) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243006692703223812) (lf 10939121680) (lf 801734195918815274) (lf 1243006692703223812)) (node (lf 135252212498582) (lf 1135007169977434128) (lf 135252212498582) (lf 135252212498582)) (node (lf 778327) (lf 1135009372759359546) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 6272640657369000624136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550643867) (lf 89620667564060) (lf 1044943972181000248) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 1135006072345427992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 9150566958536455831630) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 7748299120674179547148) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3244349) (lf 6272631656766815633428) (lf 4630683653)) (node (lf 1315106069726666786) (lf 138551552802940) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 43435743043599) (lf 9150593952646429409308) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 1004406082137194534) (lf 7986896947) (lf 7986896947))) (node (node (lf 24740957921293) (lf 3342697) (lf 8560136017098110894116) (lf 24740957921293)) (node (lf 1466419) (lf 1134990677302771728) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 123157382692910) (lf 2039961) (lf 2039961)) (node (lf 66528306077753) (lf 15838576735) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 10939662352) (lf 9002857878166480322602) (lf 10537312389)) (node (lf 103916399648939) (lf 113257214492688) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 123157382824032) (lf 876647) (lf 876647)) (node (lf 9445872510601273245884) (lf 7748434226463977652232) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85835946946058649289785356) (lf 107214597963820) (lf 9002893916859104002108) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 8265123213309972791320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 9150593986731289870426) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 8707601870102859120652) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4765048839) (lf 3539273) (lf 103364025614356) (lf 4765048839)) (node (lf 11208532105) (lf 107214866874426) (lf 11208532105) (lf 11208532105)) (node (lf 12470404365078690807826) (lf 102266661453868) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867109) (lf 1004423674591936554) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706443) (lf 3277173) (lf 129753378816036) (lf 13892706443)) (node (lf 103915996995733) (lf 100059182366736) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956933029609626) (lf 963880277192015918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 7305541231908302716936) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 107214464548888) (lf 129753781469226) (lf 14429642899)) (node (lf 1423171021246398492) (lf 702645107706527768) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1925315) (lf 9298276005921082507318) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 8560172030501967134728) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 123151745310764) (lf 8117459212916736180292) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 85769423519772) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 1004396184519131144) (lf 7449960491) (lf 7449960491)) (node (lf 3490079) (lf 93467883945996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852209157) (lf 3293523) (lf 134150351650836) (lf 40133852209157)) (node (lf 90068884532267570048622626) (lf 1135024766928781398) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1810629) (lf 1008908577555300396) (lf 1810629) (lf 1810629)) (node (lf 16712114405) (lf 1826872) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 3473789) (lf 8707628905994274553894) (lf 10134659219)) (node (lf 31339772796967) (lf 138546786975760) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 123152819290158) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084845) (lf 8117233999950018412552) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893333) (lf 98966986522652) (lf 129754318340146) (lf 10268893333)) (node (lf 1548449) (lf 83570400264216) (lf 1548449) (lf 1548449)) (node (lf 15906709733) (lf 8265069196502723313736) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 129751499767816) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 107214866432046) (lf 111063962566726) (lf 1319055)) (node (lf 58829979639883) (lf 927840489754443804) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722662957) (lf 1004406080392364044) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244331) (lf 1098955282677432332) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 7305793435686459179020) (lf 286725)) (node (lf 1237135) (lf 123156241842222) (lf 134153707094086) (lf 1237135)) (node (lf 12175328519691862294538) (lf 1116991674104348700) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788191944845590572) (lf 1004418175020449804) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268778631) (lf 3473751) (lf 8560036937906308562980) (lf 10268778631)) (node (lf 128655344099490) (lf 1117012567442522202) (lf 128655344099490) (lf 128655344099490)) (node (lf 2007189) (lf 1008916274136809516) (lf 2007189) (lf 2007189)) (node (lf 16443547829) (lf 12617244732) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 3408255) (lf 103365233573926) (lf 14161207443)) (node (lf 65424633258023) (lf 117659824472080) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843421) (lf 1135043453861691438) (lf 1843421) (lf 1843421)) (node (lf 68727329366109) (lf 738665109437841416) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805780617) (lf 837759151358033948) (lf 945859281344233528) (lf 10805780617)) (node (lf 565315) (lf 927825091356901400) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 981894677446475848) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 8560280116893024223240) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3522871) (lf 129751768203276) (lf 1597587)) (node (lf 1335331) (lf 107214867431482) (lf 129756465823826) (lf 1335331)) (node (lf 14832672909) (lf 9298059818845317169180) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 1004400584444756004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 3539297) (lf 882795691481956388) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 83565970915344) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761481) (lf 1117015860944044076) (lf 1761481) (lf 1761481)) (node (lf 16577880247) (lf 1062972120894373958) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 13087703056) (lf 846770192461004842) (lf 10268876947)) (node (lf 1405189058262908952) (lf 102262098051088) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827023) (lf 1135017069340753992) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 9002758780282980319240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 1134996726765027356) (lf 15570108472) (lf 14698111115)) (node (lf 13490495621) (lf 837753101091291160) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 1117005965339525198) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 91269397528596) (lf 13221568645)) (node (lf 15369412773) (lf 1008913531129298998) (lf 15369412773) (lf 15369412773)) (node (lf 131405532717199) (lf 12079972396) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 1004418176765280294) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771370446980) (lf 3285391) (lf 8560172045895129923620) (lf 85771370446980)) (node (lf 100617462112403) (lf 837755296490422288) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 927841584031383598) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 1062972121699680338) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 138546787147792) (lf 8707746001783609655338) (lf 1677910035)) (node (lf 138001260109995) (lf 1135024762163740688) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1135043457619820664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 7305757404690416893960) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 109955995164716) (lf 120958896275516) (lf 86322065875085)) (node (lf 113812943986823) (lf 9150593950447406153752) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 1117015860944175200) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490073) (lf 6936723446222775697420) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 7748515297854340235284) (lf 11208351879)) (node (lf 1351817) (lf 981894683016511560) (lf 1351817) (lf 1351817)) (node (lf 16309248211) (lf 123157382692908) (lf 16309248211) (lf 16309248211)) (node (lf 1675407238955417700) (lf 1004410480989077554) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1224988445433233416) (lf 3408249) (lf 8560280132286187012132) (lf 1224988445433233416)) (node (lf 103915996881045) (lf 123151745122320) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718605853) (lf 1135017065582231598) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 8707493781512778776584) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253401) (lf 83570400452632) (lf 9003074050948594499626) (lf 1253401)) (node (lf 16980091067) (lf 8264843990133075312664) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 9298059835337991585850) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 8117459179931387346952) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615890572) (lf 13087146028) (lf 8560199085085080240196) (lf 8117414157133615890572)) (node (lf 1477237857281671176) (lf 837755296490569756) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15906726091) (lf 1004411577682149384) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 7231925394598193938444) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 9002893890470824935436) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 7516741678) (lf 115462277578826) (lf 2214830105)) (node (lf 13893197963) (lf 819740901605031964) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 1004392886789505044) (lf 1957999) (lf 1957999))) (node (node (lf 13490135177) (lf 3391835) (lf 6936741473815424745508) (lf 13490135177)) (node (lf 33538124898341) (lf 123158389456992) (lf 33538124898341) (lf 33538124898341)) (node (lf 65426781003847) (lf 981897974504865836) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 1004413780731969604) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8560172046994641551398) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 136351522422800) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 900822192135667770) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658419804) (lf 7453223270889304653832) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959660571) (lf 927831143905607708) (lf 1098981670956531768) (lf 3959660571)) (node (lf 1614019) (lf 1116976278525034520) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 9150593976835685220424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 9003056017858387312648) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3309881) (lf 9002956940865608237068) (lf 1409359877)) (node (lf 417827) (lf 123157383241824) (lf 134155183489116) (lf 417827)) (node (lf 120959836651660) (lf 9298086840443081441308) (lf 120959836651660) (lf 120959836651660)) (node (lf 1657395039200706664) (lf 11006631972) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624500363) (lf 3260771) (lf 990882084149461028) (lf 13624500363)) (node (lf 61026049810471) (lf 900803493189845008) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711868617) (lf 1135043453861691436) (lf 16711868617) (lf 16711868617)) (node (lf 9150697582724241866934) (lf 14093639762) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657349) (lf 107214866432016) (lf 1098971775351849002) (lf 86321931657349)) (node (lf 67624059232299) (lf 963880277192015888) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695200) (lf 1135020367875637326) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664395965) (lf 7305676339897124077576) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944730714125) (lf 4496670764) (lf 1098999263142838328) (lf 15944730714125)) (node (lf 47834058006599) (lf 900803495874592792) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 9298140915524447191126) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 7231862344203410636812) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 93468420816916) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 900827140340645946) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1071978770998050958) (lf 113254932529196) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 122606955462698) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3457393) (lf 8560181053094384680996) (lf 3154255887)) (node (lf 133602945163411) (lf 981870486713761808) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 927843783054671918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 5460866824533992112136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691175955) (lf 878287699444989976) (lf 8560181056392919564330) (lf 3691175955)) (node (lf 1126003273486385306) (lf 1135026961187029008) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876163) (lf 8265105215404137693238) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 8560136001704948105224) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 113262784528428) (lf 8117513251714218213436) (lf 88521223348365)) (node (lf 127007486173319) (lf 9298275989428408090648) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638241481) (lf 122608834625599) (lf 15638241481) (lf 15638241481)) (node (lf 3473693) (lf 8707610877302113878028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 108861583835156) (lf 13356032135)) (node (lf 127554490237064) (lf 109964249923656) (lf 127554490237064) (lf 127554490237064)) (node (lf 8929206034056095482002) (lf 927841584031383596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 1062972119552196658) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 3539321) (lf 9003074047650059616292) (lf 1204243)) (node (lf 846776247694688404) (lf 12079972368) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1567320846287716380) (lf 1117005965339246638) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315739) (lf 6272559592575707807752) (lf 16846315739) (lf 16846315739))) (node (node (lf 31338296188949) (lf 1135014318682636312) (lf 107764085456946) (lf 31338296188949)) (node (lf 16980091061) (lf 83565971079192) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 9298140900131284402234) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 7748542312855034740744) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 138549404860460) (lf 129755526299716) (lf 221199)) (node (lf 15638012103) (lf 1008892084880785436) (lf 15638012103) (lf 15638012103)) (node (lf 16846250155) (lf 1004423672310235144) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 846753699786588172) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 111060070252556) (lf 1335429)) (node (lf 6509830169) (lf 136347495456814) (lf 134153975529546) (lf 6509830169)) (node (lf 129206509461643) (lf 9150422815860589019164) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 122605479067668) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3293533) (lf 7748398213060121411620) (lf 2885787659)) (node (lf 59927477723179) (lf 1135030264486920288) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248573974) (lf 1135020364117164076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896951) (lf 1004418178778546244) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182728842672787832836) (lf 107212852920336) (lf 127554489745446) (lf 10182728842672787832836)) (node (lf 100617260679318) (lf 963870381587218448) (lf 100617260679318) (lf 100617260679318)) (node (lf 1826911) (lf 1008908583192756282) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 8560027915313891016712) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 981891931620196380) (lf 990899676335603768) (lf 6107389979)) (node (lf 1613893) (lf 981883685014552600) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9298276015816687157320) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 8707908114877520871436) (lf 2483134469)) (node (lf 1466531) (lf 12080513091) (lf 9003074085033454960744) (lf 1466531)) (node (lf 129757137633420) (lf 981870488190664732) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679251) (lf 1099000915631702052) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740152582155) (lf 3211625) (lf 7231970443788607258660) (lf 24740152582155)) (node (lf 11142328850567594852390) (lf 1008889885857349648) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1843353) (lf 113261777895470) (lf 1843353) (lf 1843353)) (node (lf 66528440295481) (lf 14967079004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876933) (lf 119859854393360) (lf 8117414162626811232298) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 1135017065582231568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1008926175378800730) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 7231925392399170682888) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237020685) (lf 12080144428) (lf 8117450201319434911804) (lf 51129237020685)) (node (lf 56630687883271) (lf 9150512885654113337368) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 1117010363386036310) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 7748371178268217606156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 9932570644) (lf 1543577607)) (node (lf 15503646887) (lf 1008908582051905594) (lf 15503646887) (lf 15503646887)) (node (lf 50033618214931) (lf 136347495284780) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 11409285162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239495) (lf 3178869) (lf 115459727441956) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 1134992876326060048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675210) (lf 1116994970222805038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 6567671468958578475016) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282175639) (lf 107212584615960) (lf 115460130095146) (lf 12282175639)) (node (lf 68723570860077) (lf 136347495825424) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 9150593966940080570422) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 107761266884616) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 119859854393388) (lf 8707908141265799938108) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 900805692213264412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 1004392885984198664) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 6936741460621285212172) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133315338247) (lf 3195219) (lf 120956211920916) (lf 40133315338247)) (node (lf 58827831877675) (lf 1135020366734786638) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728661) (lf 1116992771199516716) (lf 1728661) (lf 1728661)) (node (lf 139104933028069) (lf 122608834625592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 3391869) (lf 7231889380094826070054) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 123151745138704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218715) (lf 1008926169741606958) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 7453151213295266594824) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 107212853051420) (lf 115460666966066) (lf 10330428900450345598996)) (node (lf 516155) (lf 927825091356885016) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1116994970223247418) (lf 7852564549) (lf 7852564549)) (node (lf 2105593) (lf 115457848393736) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614215221262) (lf 100066497314862) (lf 8707908145663846449220) (lf 86441664369572614215221262)) (node (lf 15638012041) (lf 819754098697355292) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930667) (lf 765688908842614796) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 990868890009927692) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 9002920912068589207564) (lf 1597575)) (node (lf 15100813469) (lf 138546787147822) (lf 9003002010946742485066) (lf 15100813469)) (node (lf 15906611403) (lf 8043681221830785957916) (lf 15906611403) (lf 15906611403)) (node (lf 16040911055) (lf 14966489108) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3440993) (lf 9002776810074652622884) (lf 9597722763)) (node (lf 59926403915789) (lf 1135043456478969976) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036119) (lf 119854284357676) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 13288333382) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 13086605328) (lf 6936777505910978658346) (lf 1243008891726479364)) (node (lf 1107986125593821334) (lf 900822184887795728) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778319) (lf 927851486481334344) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 6936723444023752441864) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698127515) (lf 107212853608476) (lf 13556596792) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 8264961083723387158552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 9298140911126400680014) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 8117234002149041668108) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 878304194132918326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339945998) (lf 9298167905236374257692) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 1004410480183771174) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887652990688889487364) (lf 3178861) (lf 8707709969688055742500) (lf 9887652990688889487364)) (node (lf 63225878437907) (lf 85764859985936) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711950489) (lf 12080513070) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515496) (lf 15839518828) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12147990677) (lf 13087146000) (lf 7305793452179133595690) (lf 12147990677)) (node (lf 103916399648923) (lf 1117005965339246608) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 1117015864970772576) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 8560090965708674318344) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 102265520603180) (lf 108864268189756) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 981868289167409176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 9298167939321234718810) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 9002749775282748817420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 8707709960891962720276) (lf 9597689991)) (node (lf 15637733541) (lf 1116994973108994106) (lf 15637733541) (lf 15637733541)) (node (lf 12470512451469747699730) (lf 109963242962988) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 1062972119015325738) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 3309941) (lf 134151425392676) (lf 13892706439)) (node (lf 134702859460787) (lf 102258474057744) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956382669815962) (lf 981894675969933358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 76974940848136) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 134151828045866) (lf 12282159239)) (node (lf 1423205656064114732) (lf 702645107840745496) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1925283) (lf 7896107285733515526202) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 8707745983091911983112) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 123158389325868) (lf 8560181070686570725444) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 1116978477548273692) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266859) (lf 801715506838388744) (lf 8255266859) (lf 8255266859)) (node (lf 3522847) (lf 8560054939110678544396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 8707854076080038838292) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 1008926174237950042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2007261) (lf 102262098051116) (lf 2007261) (lf 2007261)) (node (lf 16712114357) (lf 122609640030264) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 3506557) (lf 97867675353126) (lf 10403094675)) (node (lf 31339772796951) (lf 100067638165520) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853149) (lf 1117015860944044078) (lf 14832853149) (lf 14832853149)) (node (lf 68727732019293) (lf 8559955857719852957704) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893321) (lf 107214464581660) (lf 134152364916786) (lf 10268893321)) (node (lf 2105533) (lf 1116976278525018136) (lf 2105533) (lf 2105533)) (node (lf 16443580645) (lf 927851481917931592) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 134149546344456) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 109964249595950) (lf 115462009143366) (lf 1826977)) (node (lf 50033081278475) (lf 963869286773473308) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930605) (lf 1004410478438940684) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 103363488743436) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p35984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c63c88830a4cb20a4193525b84b644328aac8b511ae496a43dc78910f53f0e13b900f1f8649927e8c0090002165c1de4fc58e121af431c91550cc13f0e015858d24c201e4016802f04b63e4c7e282ed05c23f447e1856b0c721af48aa8664a4db1e0445b5265806600b47e4c25b1f91496e2e3853f0cbd455646c878110560ca2807c277103e00c486d8fe784c6421240fc26904b6445a3fdc0330b0647b22eec02d0bb91e563c4881e8bbb096c1348fcc89a31e0442a4277835a033c03d807901a200c401582770bba06b426885990002001c12887ef0f02218401987950056002400180c7014602948a0842922ba1e4c8aa47958b32000400382510fda1df4414802b0bbe1634930802d005e3e6c7f982e124ca3fa23c9c5d90809177e00080070b3209443f6877d116a00cc016802f00563e5c7f8879324c23f9c17685df24e11e4e2b3858b0b8e177e35e900e89a300c401584d10bbb49f429cc0c701464252268c02b0506031c051826922b50a0e0168033046200bc0158007000a000493f925b04d23e841768ff9207209ee17e8639049a0b043f788f3103509de067807b03ea07cc0f781ed005a00bc0038003000209dc141859904a21fb43f7877d0f02224445a87fb10ee09fc13d85390a8a176c2ee85df0bc217142e3876b0c56232446588cf0f2e1e4c3ca888d12061f34450874b037a06fc348835909a10a0e13b81ad019e0344141927d006200ac0048007000649b42f0827f080a49e43ff527390be485647888be85070a0c13b81ad019e034490a4fe79f2e0b847f35269898e1182933c7670c594856019802d005e00ac93f80c7014a49a493b92670bb6178490a52678056031c0528009000e000c000827f0ff21fec3ff877d0f021e3445f87ef10ce094420292750a6e181c3869267084e4842934c02b006649a292ec8f30fdd0a0e13b80cf000e000414182510fda1df4414925ca4db031c05290d4a4bb01e4018926524e514f62c1858d0b1247da141c0070006000429e827f0ff61e043f7824d05fa0a0a455c48921bd0a0e018927284ef033c03d81f503e607bc0f6802d005e001c000827724da166412887ed0fde1df43c08891116a1fec43b88ab050614e42a285db0bba177c2f085c50b8e1dac31588c91196233c3cb87930f2a223448187cd11421d2c0de81bf0d220d6c268d25d0a6613442754283819e07cc0f781ed006200b40178009000e000c1418355037a1f2c3e787970f2a20cc404833705561b8c2b48546a4db09dc0d680cf01a200c40158009000e000c000926d04a21fbc3c087fb10c222ac940927d018e029486a85e108094a060d680cf006600b4017802b000e000c9408355052e0a0c2f0927f018e029490a527f846249fc92d5281819e07cc0f781ed006200b4017802b0012001c00181bd0f961f3c3cb87951066202415585db05060cdc37185470ace49dc930526d84ee06b406780d1006200b40158009000e000c29e926d06aa0a5c14187ff0f1a219c9408fb5018e029420290d4a50300cc016802f005649a493a927f84d23fac1708fa0a4eb00ac0048003018e02942029215a4ce10a490a526d8b3a14f429b8277035a033c06881f303de07b40198031005a00bc0158009000e000c0de87cb0f9a1f3c3cb87930f2a20cc4658809055649d4934927d018e0294936527d806249ee0168fb4a4f31e344335275819e03440f981ef006200b4017802b0012001c0019275018e0294936927784d245ec8e482dd20f149d693a82691f523e4416e8faca4eb3fac80082dd1f4149b686a840510be219c3be878d117e1ffc14183370e7e1b7c3168600a4d349842c1858d23d91b163f788f30ff509de067807b00f207bc0f68031005a00bc004800700021b1412887ed0fde1df43c08829116a22ac936832d04ee06f493487cd0f9e1e4c3ca88e71012499415585690a8e17142e3868d0c721dac361526d90361fec003800500060b0c2a28282a4d31b1400480d10002033c00382510fde1e0443087ed0efa20a40d6807903de07b4018802d005e00ac00181bd0f9e1e5440482ab0bb6499493480c7014a101493690d4a4cb0bf419146c5819e07bc0f68031005a00bc93286c5065a0aac0de880911a21f3a362c0cf24ca0ccc2cf859d0b3206b403c80d103ea07cc0f781ed006200b4017800700020a5c0de87cb0f9a1e5c3c9890311ce1d2c36288610f021fbc12682fd24e742ac936c269234d466613491988d8b166429e802b0012000c362927124da031c20280a5233d49c6003800105fa0c9c935824ca4df23c43f6526d806200b4934cfab04d24092362c59f0b3214fc29e8537000e000493486c505fa0934191926b8fda23c441452698ed61d9430088c10f0a236c333526784d2479a932c53f0a7a001c002800305860a0c40ec81d24c7238c3fe52618462092292fc5990b8d4976004800508bd496e12485830b1a402a92cc0ed24af228492ac8d10f65494e0ae8161005149460af815b0051493e0aa81530051493606780eaa49707cc0f786df06721c54924c833120a23d2923c23305094916080864b05a9490e0fd820103c549063a9875107220e4c229523f8ad61af432f423f845208fa91ec74d033a0d3291dc06700d6082a1cdc387073548e691c923b005a00c47c8523ba4723bac01b8ecea47300bc01a803b1da1) (ReplayFast.packedGroup 6 0x167e2cf863d060e151c129879111654b86376834ea5bf06740f1428b8be202bc14542498462162c1718248a5bb15b42e352db845a025c140477d85321df296ccb53017a30f296bcb6b157602f45bf52d583ea1e92969c04f02854b463b38712a59f00e41d052cd845a027414052c584624b121d0c57307411df62b985db070e08b404b80390ef9213e44c884ea597162c34452c981ee00ec43392c78fde04723e0c8990f814b160258248a58716143968688a5830e1c0db8fc5250a4afe42887c390861f0a37cc5530aaa1be295ec779044a0e0a95dc7790a691ff63ba87388f6708643b785190c2e0dec067832b1136228448288d10faa203448187b3119e4ae415d80e901d618ac31682710b32016404b802d0bb615a414087ff0ffa2264471878b115a1fc4007854704a6053c34b81f70e96062c36c834ea573185c1bd80cf05714ade47b88f911954ad630b85ff0c5514c628c876f0a614ace2b887090c0d4ac62ba85db045a025c121827f03ea1f82957c8190f714ab694a87710ec14aae1c885270a4a0f62954c09d04fd20664788818a54f4a9c2bc857523f54a9e864857121954a9695291ef0aee48d2952c5710ae647c2951c10d08dd0c2e1bc830aa5431e04424439d80660e72892c22d045e4492167c02924a20b3c18d529f920a203294ec5190a6206fc94dc89d0f9b23e43e652998c5a4a5e7e1886aa52b1ba43738564a52707bc07452918dd6141439c528f8322133a946c6170c594a2e377846709b5228e45288a2a5131b940cb8336a50f19e439b41e78caa043416a41e583ca07e40f352718a8e49c4303528581ea047a941c56f04814a062d0805d077d22de041879b8fc61e06479879a83e721243c088b703e549fe46087e4a4fb1c1c30352778bba211a1ccc387073149d62a39271917e23c445452698e0e199a121c229006e0a7c121525b8bb21812922c1ad023d48561c383a0a2ab176c14c8604a20b031c0e381cf041543fe1ce8607208f212c460c8e311813f9e0e980c68f1b213c3c687f98fd208fa3c4c78911ba199a3bec2810ff21df442383a09fa31ab40b1831a90bf217c4788846830306dc060417b830205ec1054fc58aee00f41d048d98ca61bdc16b48ab81ee047a433c5790485218610981f70a5e1f54482889a90ab0e3431b80f708c1207e08f87ef8fce1efe46387be8fdb030442f88f10f491f1e36486cf0ec11e5e36387858f8e229447645df8dd6136a2c9c0a3018d14f636686d50ec109ee2ec8606849b15ac3cd87a10f021e3446c88bb0cca07ce29f85c681ff1bd41a540fd81460a22004c0ff01fa082a003c07900f6033c0038009049a00c40f98538849b00247e281f3805e00ac11881f30b1a10a483d8269049248c48d482e105da096c8be9235049a44620f9c033046200bc01581f320ca47bc2c4919504920bb4170825b23e245bc126910c84ef206447888d6849b1af493841f3806614f4019802f0056455413d881e801349f43cb8276800f07cc067807b01a20324018802f0bbe0934821824d000e3f141c7803100560024001841d21aa38c42ec840510c21e043f788550b263f4484290cd046601bc3c281c7039e030c882478587462fa239ec2972131001e1268031005e410c3f6824d00620024001841d084e435486d90d90bb2101443088630f021e143f788791fce002400380050002094429f847b24d2435a39dc73b0e9a1cf23fdc06d00511fb61268fc48f2708dc1729244849b00bc12687fb0fda1074839825b0f2622ac82347ed8b1a00ac930841d05c20b9c17687ed04b615a488d91072206444c87f87090d7a1e4c31c88670cc21e3446f47ed8ad216642c987ed0fde1df43c088b510c2171c3c992170d7a467a3c9c00900061e4a3fdc033005e1fec832519982ae0622882c20b01fa00a23fdc0330056441493082ed04b647c43fd910ca20b162c01991f10066496c3fdc5690b32164c3f6877d116a171c35e9194889f149c22747f784b64412126c02f0ff61fdc1268033005e4554019802b103f207c93082ed04d247e240fc5830b1647e23fbc02f0fee1fee13490788fef1fec126c58d083a00ac93082e10012001c001800104d2207c90991a7049a45ea3c8c7910fed215e3fa88539132215a3fdc033005e00ac8aa87fb04f74984170827b2331093617e85d9080a214c126427b800e0014000826904b645c413d910ea2ab09a483545dfa4fa033c3cb85dea01f48543fc4fc98e9618b44818fc3920a2322455c59310a71fbc47988608f2f00b401784851f351ae612d8fca8d6723c442f45df80f601e413bc033005a09dc2ef8fc88c030bb42c592608bbb1df44294593800e00042cc8250850700cc016900884ef0a0c2ee41f3806209dc7e1915503e614e621490dc83e7455413b8031005e410c455803104ee3f0c8aa841d21aa1764001800901a210144318785115a217c3be88bf084e4364017900f0ad206b403d81ef03da00b401587070c0e180429c8297037a1f2c3cb890303e6164a0fac8f10ff107ce35986b90ad207d40f98009000e188c2dc874b0c6a151a8aac2771f8b00cc01890c29f8709dc93e45938ad207d40f988b522aa171c38186fd0b2616543a54277a01e09dc03c802f1f86496c2c6802b24c210a412d90472206446417682e105ce15a488d90ff1f8a441a92dc03324b5)) (q (ReplayFast.packedGroup 6 0x1c5438990ff012e176c31c80f50c0a22fc0fa8819115209fc16086990c3222ba9c3c15706354d0e30a9342a70b0fec21953838a9a0b529c0c1e706a14dfe0d484dca6fb1f343eb537b8e2a1f4e3e98900a6f30a7c7ee5377832e1b9419c532783864c9c074537582ae0c729b9c3c50ac94dc620584d8a5274a4c0e1536f829a05e29b6c5a708954dae0cf84dca6d3185421f5367816617d421b53658b660f5a9b1c19109ce1b742675361881613729afc29f04864d7693f8606a68f084c9a3535b843604cc0ef5359881e02c2999d3330c554d3e3b3934f0a614cc636f89090c2e09cc464929f10664cc415c524b8dbe1c5492588f5253e0ae2286c50d0a694d5e469862ca6ab141c29a535388164d460d486f709b918be1e1844c8c5318bc3a08628a69f227445088dd119e1c543a3862aa69b0e8c21b534b914614ca9a4c60b0d021cca9a3c5312536070a9a2c8a310294d0e068843ea6834954075533f890610da99ec18f03854cee0e19339a53614ba99bc6eb09b94cd630a83af088114262848534a6674cbc299533183de0ce2997c8a311a54a3694688d591aa03aa996c86b0f594cae30d82baa653070c0769327a4aa1f3a992c87b10994ade95b8714a64714bc990c715263f237444e52e58a624b2692b80eaa583213c3ee52bb915e226a95ac78f11354ac602f806104154aa63c587dca4b34964298529d83ee22ca947c0e90c5623563db88d4a50f15dc986528581a203aa941c76924fb13a429752699076229a882c10d0caa0b5a87fc7130ae21c527f3c04922092006116880090c31464430490f870e43fa2cfc22b0b3d24361f092e49217084c94e49098ece4ad2482c57124d123e62b8927c8c7b0dec31e48f78a424aea479c22925910e861c383a091e30a7c958439d870e0e72475c03d2581238e2f092a891a3146c94748678076219a452c229250522660208fe690e300f494248458ee24a1a07ec23501f908ee114823a85730dec15c427d845a09f2140c22d050109fe116827e88130e2c20443b987120ee21dfc389077d0c361bc830c84a708ac129424f8456093a128c22b04a10aee1bd82ba856b0dec15a44058716101215bc37b056d09061148240847b08a411e42c3845e0b0a22fc38d08bd0eee1c483ba877b0e241de43c187120f0222dc38d08b511761c6845c899f146c267443f8a3e10fa3ecc8450fb120ee422883a904f21144134817908a205a3e4c8450f911ede42287b683ef22940fb47d1914a1f4242dc8a510e11ed645287b49087229442d400f9086003a3f5c8430fd51eae42187aa8f47210c3d1478b91321e2a44bc899112d1ea644c87a890fb226443e48cf91a2233a437c8d110dd204e468881290132344404488591d6221242cc8eb10b1237647c88f6911f23e4447483591f220d2402c8f9100922be48288ae8f1f24143c7488d920a2232440c905110121ae482886a9067241441948c7918e237244ac8c7112920fe463883e905b231c416489391c6224a431c8e310c520f6471883c8f4f238c3d3482b91e620aa454c8f111511dee478877a90eb23c443a474b92161d2a483c90f0e95240e483874a916724343a548b192121d2a457c9030e95151e4578546915b22b42a348a99152151a3efc8b30a8d1f76458854683ef1f740fb47db8fb607da3ecc7df03ed1f563ec81f68f1f1f540fb400f8f1e003a3c5c78b001d1e1e3c3800e8f071e0c007477f8efe003a3bdc77b001d0cee1bb833a866b0ddc19a433786ee0cda19cc3770671133628d84cc892b147424a44938a3a124a24bc51d092d110628f844088070e2c20144078716101a200c38b080111861c684608a5f1464297452b8a3214aa296c5190a594c1e11a93068bbf148c2ef52f5846a4bd2298c2190a614b362f092cca54719549514fc5870e3f12121c5750485236611b88d8a5130ddc944528187124a02945c5232515114e2938452850b08d41424289846a0a22143c235050d135e29184d688330e4c20c444d8a4e1132225c52708951146293845084b308cc12c5247814e491a168c23705a10b5611b82d488df0e5423743d787220f5a251c52509450b6611b82d885a708dc16942d7846e0b5a146c23505190f661c883d887ab0e441ea43d187220f421e9c39107a5137e29184de89b7148c26d44d98a46136226ec52309b914d62908534a6070e44981428b846a0a2a0f3c23703cd4c762bf8688a63705dc98cc89f0f8b23ac3e247d78fae07da98bc03d073d4c5608f9313a57e0e7a988c0f725ed22264528888904723ac411530f80ce082a986c665073e4c2e42788dea61303d497b5307814e0a22982c7c111bd16c62d885a90dad4c0e03785b307b14c0611b86ed0dce0b621cfc387073d4bfe0c781c0a5fb084c45381c10fa721143e952fb8dda0d2a299c5190a654be60ab83169e9b1afc77ec89f11d323ac4744ef19de23bf40dc81bb1d9d3bf677e81b51dc53bc67788ed9036e3d3297bc387007a047495f839ea5eb0e4c2f88564a5e701242c94f1f83f208040c448018bb6025c2a3827f1166210c4004eed9e3e3bb40da8ed2a5e307fc1048188a5df4bac10d820103c14bb62d885ad0ec10b0611782c0a5d7086c0c452e98dda0d32973c77507054b962cb805b0b8e021445d87a191321e82971c2211f870dbc1c1480d9f86203231ec0cf0575) (q (ReplayFast.packedGroup 6 0x2096186934b1049541e07b863708bd54162b793cd1149540e2bc82408f371e6c11f47ef81ea1fbaa80c5b300de0962a7fc03b02e21fbaa7ec55300360962a7dc6fb0ccd53e62ba823f24fe09eaa7bc7eb048153d604c94f38fd21ea406043b98b2e0ee2a78c49929df01941eb54ed813a178420354eb8fce231c33054e9821a195416c54e780060014140881d0585539608e93050cc9538e2c492c4a9c3025c06054df81460a123f7c11d0fde2292a6ec3e10b2e0efe02d83bea9b700ec08e94d98fde0902a6bc3dd0b2e4b72a6ac5a707ad534e32180fb08bd53465cc8b9d972e138c5ce54cf918e1992a66c23f29971994a64c8c70fcd531e31c8664a98b495ca4f54c38c2e18aaa60c3770dbe22baa5fc03f0f1a0e62a5ec55507aa52ee23684a28c9f194c32754b98dbe1c52a5bc03b047552d634886bea967036c9ec54b18d22053424b544b84320344a2585328e830344443888110de226c2208741293d52be0188579295b02143cd8240a9570164019808525420e6a3fdc20b020e1feaa54c1a90dee136a98fc769263d529e0c794a58dbe0cda47bc22511ed528e3b484e30a5d500610c9400a9430e8c245549f843214ca9dfc35b04e64efaa4ec4e90385526e0a686910929526615e865905ed4dee1ac937aa92f209c4535495a4a200a4163831aa927084c0c884e52675042e190810a861b0c840a58693061952465ec8ca309ca2f825ecc4e309d22f62a47c5ff0e2d52360b184a2a917138c5b654898dba4c8aa43c21702f1521634886c298e3052c0a68c708217052ca4141078216041c10554838eda4eb610b93aca9030674105547f89f214d2a3ec19d069d51ee0cf841109b951e628880c5075610da9f8c07f27e1511628893ab288a00a2a3bc76f0bfe1b742718714a8eb08749735361851218749b0547383364d6606e9358a8e309cc9bb546f85c24f3aa36c0a328d55026a04839ea8d717a4144546990660ce29dac5012769519ea1781a91a7e0d3a9b9c203260e0d3a9a4c6e5286d4ade1d1850f0dd6102c95b934909ae10b410184670c124dcc22653eb915e4faa949c2110f6a1f44949546581a20844a31d28327f7495c07441378ede08649fd4127824e04dc0145461a7da03a29d0d3a101d5517e02080c6a56b14640a692b50a655146a2881a305a151762c28688a8b70164129545980fe05e2a28c1e728a20b4aa2bc5ef0519515636e8714a8a70b5c46c865509b5514632984daa89f010c048544d819e2354484544b887e512643788a0a88f0c5c35382d6a88b066409581dea8870404168531f8a5e4c7c389544181a2033c677543f88de122aa1ec21527f550ee139924aa6471da49915439872a0e4c26c543784e64ae4a0c8338a86b09cc95c5433833a0782a18c1f101d550be209942d834e1372a15c01d0285508e2059422a8531d9c10885ff276f02f4947486da76e21b2a13c7d910e550960a8869b2539508e3a6875128431374101844ea83f1f4c0e1541d89f64d4aa0dc7d11071506641a880ea82f185c125863ca6f7063c36f937b038550563e287d4a69f17fc9a754138092031aa08c20309b949e6220843f0b2e49e4203540f83260cdaa06c28100b2502e3c587fea813171c9cad26d10914e4e02192b100514dfe98f852ea6c317c422753558b5e0f5a95bc6eb26c1351e3e681c29a8708943bc93548a131dcc2844d3f85120a142f8937e9a370114660c58924c131ae95b8908892705342998493180f221444f4b0f84e20d3a286cc07043a2c3c69f87790a192c3e6a18b0f18d64f9c6604c079a864e4c6a3877518d62c3c60380bd04224e5466080cf273e03a468d87ad253e4ae413892e1280f07e41c15393a726301aa02d2572785500e447889ca803034407453ff8a1e10da9fed3a5073d4fee30a80d1251d4fe6440889b0a654fde451852e8f0f05240a382c10f2a1e1a9dec18f27794fd6406862aa7e706640cd8028a77b0d649de53f1829605e29f7c19f03c521763db885ca7db49543ed53eb919218aa9f4c199025607829e8c617019e21cc43587b7102e23249e853e78ede08649f2d3e10a654f8e05993c4a7c3185c067889b11424a7c92a88cf27a34ae49e880e8a7bf1d3c3aa8738a7bb1eac46253db8d4a1d829ecc61b087d4f5e378834d0c9f193c3b053d58c360ae29e9c21d25bd4f4614c862aa79f013c93053cd8b8e49b43f15279a4f21f729e5c6f5069d4f263f0823ea78f0d6c80153c5819e185c947469986b21a629e1c0cf01d14f063b4852ea77f063c9dec6df067104be2f48286824704bc0918028a77709cc19c53b990b622ca9dbc885092d4ec603f80eaa72b4e541b893b0a76b1bac9d9c19f26c14ec66a38d43272a0d4c1b28c6b1a364cc466053af843201fc9d6c533263205e29d5c0c5027a077a990c76f264214c29cad3951a854ea623a8732a72b2c3c6038211272a301c1b38c6b1982346c9d3c0bd273d4e963f58850a74701fc07693a1a4ae14ca9cfc0cf04e603a495c939da53e1eb29cdc20703114e66928831ca72f036c2205395980e351c9c9cc6b161e33046a18211017a033c30b8767272317fc947538f89d24d1a9c6c6f709bd4d1e10980bd0a624d1c45081ef24aa03a29c5c3af27131a6c0a884968d331b7c0c7837709d21da410985191136227441987cd11ba0ce419b81c10386) (ReplayFast.packedGroup 6 0x40417082d69c9f3aec2cc8597090e574a6f7c3870bb608b46f747058bb608b42b48705070e411c7248ec50c6e37be96092ce8e0b176c14c822d0ad23a5caec87051d3118162428ebb0ad2123c23b84870c0a394474b95d91d323a7411682990bb61c161c687070c6e49c2302c6b1091e0fec38286051cc21af4727460580720a64af186051bdd1c16290852507b60f741f195a5098606146f346058bb60a6404b80390ad2148428b85230a4e243c72f839f0e0a1bfc346884710a2212c0fa87ab1182559c13f94e1017e18141bb84e709d2033c3118d9b27724f626f7c6b11d9637bc1768eccabc70a6401c84770d62411c7628def0c6e397a823c38711f2411c9674ecd8bb61ac42b4890f1cbe1bec31892ca9cbf176c1168569070e0e7c423884b115223042dc86049c6b3aec7108e350ada15ac7668e9a9c6b1fe471a8e5f005a099c6f84e5f9d76115c7108e5f2bd60e7c74d8ecd1cbe578c45c88c708ee3b1c31b95fb0cc957ae7108e5f109249b4af195eaabfb18dca9f55e3abc6171c74086bd1d9b122476655fb8d7a3a02af5d5eb1c4157e631b8664abd702cca86c481086d1fe6a8687f91d7d578e29285270b32165caf5553b8042050a72fc3db2b4a3a9c1ee84851d351fe670f95e308ae123ca868e5f006e3aec2b7953b035a1fe2a9dd5e308ae123ca868e5f006e3aec2b7953b0ff31fe4a70553b88ae5434a9d95e2abef370c2728dc8aa773aec24085db091e397c2b7953b0c0e57dc75b553b806e15bca9d55f78a42148c2738bd91939578eaf18456aa7723143f5953aabc7123c72c4e5f853e0a4472f550d88ae123ca8682911cb1543622b841b006e3aec2b7950d10a2578aa86c0371d7615bca8655f589ca327aaf9c101028557c607d82c2abdf0f8c1ce55ed8ada5782af5cea72606392aaf4c3e32a45579e01c802d1c56099c6f2445788ae120470f55e58bd20a32af1ce952bc30e7caefc3e307ba3a84acc8decabbb16642cb8e25260638b29f6d3ed01d5115e22b8e1eabb7149429385990b2e384c9818e1aa84f30942728d8e88af1214aed443fa84e10fa1dac457076a1deaaccc5250a4e5662aedc0b3085d576629285270b32165caebce3f26063a32aeac3ad07f1574e29285271c9a4c0c7544ea582020b5a6f7c5210a4a0f6c1f184c3030a37ba724c5250a4e16642cb8e4926063a92ae8d5cb0a59573e2f4860cab9b1dbc99955cba65e18aaae4c037047d571e2639552ab8b162cae1c2e924c10b96325810105ca0b5aae0c58b008b011493055bf8d7e23a445855bd80ba16841de55bb8c6e567c45555b9842e1db429795b79dfa1b1aadac14d042e1da498d852eab67085c0bb87c52b63227c29955af8bb221e443d8863109a101c00183a08fdb1fb420355ad8bb2131c20047898f12213247cc29911f11246aaf8850891f148c29380af0be2106221ec64b05ad10ee248848f087a10ec94e40d98036031a06ac0d501b21deaad5d58f29c6077aad4c58b25895366a6c8116a9a3148429194d0ab4f149429192a2ab4b1494291852707a20f4c2a9801b08311e3601f878cab47566c39955a18d0a1cdaacfd3050ccd0b2618d831d0592095c2b2559d8d0a522ea45959d177a13a45e1559d89ca139c5e453d581b64f52acdc04f0c0156661f89586ab2f084cab5852eab2b4afc08c559381ee18dc95455918ede14c4ab5d32f0c591e0e3d387828b8b21443d185c52a3550f6292852301de03dc07a8e071bf2195423752a3872a4a8a2e2c84924da21443d188470bba165cab5805b0b8a50f40414e019c024c0c6fa558f8b124f3aac6c5892b170b9c9e755898a4a149c1ed83e307ba3744700958780ca0f4aac2c60d0bce10ba38bc7690e2d560e37b81a9069d4d960379364a9172d94a458b66a55f03d431c811d255e0b0a128c05d04a153de2bc94f6aa730264a9c558185223cd2abfd56703ea4f22abec54508c11fe614f87a90ff155ee2f49574aaf322ac23088750f71208643e8820aae355c41ea5577853608faabac33d051955ce37584d6aae310e4ab6556f871a03e404a877aaadb0264ab4556b8b2e0f8402d83bcaad3176420255678bb60a6496d55658dda1cd2ab1c59928b51e463c887deaac3165c1f085c690ff21fcaafc7c30239557605680af069d20f6356948c86c308fc1b0883d0fc9556e92e87e2aab315ecaabc03f0481554e07d9552aaab15ec01f823e8f1b1e3490a55538c8611826b7c00d058530666b78d7509ca3062aa8c8c71185553e2638460aa9b1e44428554b8a7e0b02aa4c77b0f71551e46b8660aa8b05c41f192f6aa8701640b88080aa8353dc470553f8d7a1992a9ec8230f6154ee14f823e91f3176c47c5539898e101aa9bc6bd049954d63f5823ca4ff49fc30254e7865a539aa99c5970b8954c606093dd04f554be3ff87a929c154b607b811caa571b4c2e95529898618dc3588664aa4f00cc1cf92a10105549623884dc8fbb214c3ee55238066214442487a324da021419092dca9fb0a1ca7e82848fab208c3ea486f90de221aa90c3dd073d547e08082d8aa3b530c406863caa2700fca898240aa37016c04255198d7a1432a8bc03b02e252b2a8ac55b0d11544e3f19511a4da535a9fec03f27fa0902a87c05b02e2021205fc097017d54363f5823eaa17176c45455098bc210129a5c889092d)))) (q (q (ReplayFast.packedGroup 6 0x85c95a53a3842a4e8a400c29910010b3e2b082ce921f15cc487553f8ad654fa3bec0970ef9197e2b8865ea913138ca4447ef80761fbaa8ec6172a39544e2b69512a91f1d9ca47549d842652729f8c21527e1519e37b9466a6630d5c99852038b4657727b1d2031ec554e61099538aa170864a85538389ca4e0a695c5851a55411e2b69046ac1700e490a5609844206229d5c51127554e3e1ad938eac0f15ecb0356038532580aaebc15f2bad5236356948ca9771a94a5d54a786b2529aa3fc21f28fd51ee281947aa8eb0db4a3a528384264a0a9d9c5032765238e11688e290cf08a443344578222115a971c77525c5581e01f839eac0b165c2cc9110abdf15b4af7478d8af61e32b01c0970bb609fab00c40f01ba1132affc56d2aad57ee2d185a50ec14c862749320abdb13fcaf6430b8d260c2aafbc52f28921102af6c4632bd7067c26d55e78aae153c2e955e380da0f4aaf0c20103f6077aa5ec01d02ba52f2aeec5e30afa1592aedc5ab07a95766034820aabaf095418e55a5ab4a575c90183e123d9575e7b18f56ab4b56947b18f52ab4b480c8ed55a387ba4332ac4d20707ba48caabec0f5103d480e1f183df24053d8e7bd83dd1ec5553e32782d6a91b11d4a46553989ca14baa91c89310f1545e67f80cf16a5543e30e856489eb13d420594230a6a07e40fe84dd0eae113aa85c0cf27f614c2a6bc5ff0ece18aaa56c0d10c2a11029fcc0a305194f6610e8382a7731854ac8538383224b3a986c21303814b7610c94a2a59f084c0e152c18eda5212955c639058149663b6821727f2526a823c3dd262d3b362638eac9d9703dcaa74e6d81ee03d473646498a4a148c324846e9d9303dca6d4ec58c961a2240fc03b103e090272ece5d09063a5274cc1d725e53a26a42888111c939862c292c30e5a156c3064e5f8eda524a72ece4504b639041ee856d090e387c01e839f10a21fac1208e309cb7131cabe95389cb3008400a80c69c9f139c6184e49805e543a720c5250a4e39149818ea09c73149429395d69c0315bca7f800b2a2d373e28881de9a571cb4306488b83ae504a2cac03b0481150e00e82d48a83121470f45378f021eea28bc03b023903562cc85971c7638e4ad380d51cb6145c017853701ee398229bc5250a4e391c9818ea28a2f382c2cc85971c761d4c3ae85b72ba61b5c35e850d0a2e387c09c8e588a2f16642cb8e3b2ba61af43a9875d0b6e1b5c06a8e5b0a421494088802f02e24bc42618e6107b6002c126808481ab16642cb8e3b0a6e14fc3a985210a4a1d742db8e5d2bb6390472f80d52ba61b5c35e84c307b60fd498695d881ab397c71c85971cba576c72085991c7614dc24195d901aa1fa4427921481ab569c2cb95991d46390407b8dcf0b2a14dc29f85410a86145c70083db073e4bdc423885102de05ac43a87c308c2117c08f84970322222c3ec80d51a560b8c7274d2b8a42149c695847f09ca3922700ce4101ee16642cb85370a421494261867d0cfe11fc7248e89023e06dc70092c51c9f09047274e898a6e1efc42692149cbf38e4ad385972b323a8c72e95db1c8203dc2cc8e3b0a6e059c08e87bf0f82213446f8e5f2ba6120caf095d89cbf14dc29f953e9c83390401d8e4e9cbb061472c4e418b32165cacc825d1c8138e62cc85971c76397caed8e391c82397401d802f1c9e09746f34e5d8b32165c71d8e5f2bb638e47208e5d1c9e097472f95db0b2e166471d8e391cd203d472d8e6182e2165c2cc85370a7e551408e95d90f82120c46f953f2ba538e62cc85370b221494293930307a2566471c8ddb07b60fa407a817125ee576272ece5f2bb616642cb8e3b0a6e1644292852704821fa43d08e61260656646ed81711cb939862cc85971c76397caed8e6901ea3984a7f8e5a9cc316642cb82611c81397e2cc85970a6e16442db811108ae393c72c8167030a396c01882410fd21e847508e5d8a4a149c1e892ab07b601540424e5b8a4a149c6f393031bb5396624385b70222115c72785990b2e38ec29b853f0ea61484292875d2ba61b5c35e84c3090a0f6caec803f261938ee29285271cee4c0c71d4e018a4a149c7004e53a4de1e62727c5250a4e5772706c5250a4e561a705c4871c3d38260188059295937ee22b8e1e9beb1c141cc44578902115a3d5c21924b1180611685692a15115e3ac87530f56387cad18e1f0f56115c3008df51c12382c383959b1c1937d6104875d04b60c743a981ff1bea15341c1804f05ce393a6fac75303fe4f3c6aec2e70705180670f84570c01181608082e1270651ba300c7530eba013c30086d71d76082430282e7279e159c2a6858d04b6099c18e8e4f1c1a37fc6fa8dd12b12166402c839d1bf61af4a918d5c9c9f1d6410281d706ea504c2c980211c6b0b541a847f9abee310a3d5ce1f2b1a18163a981ff0705115e22b848f0ff2181420d8e1f2bce396429185270bce1064049841b083e3aec7188eb71d2a5634af68e8910a21eac3bec29503760302302ce1f0ff238c471a845709021812382d39525b918162428ebb0ad2123c30287051cba39441c384771cb64b3c4268849118e49b43be86370cbd1df62478ebb1c9e4b74a6b83db2b4a394a32fc7070cbd1c162428ebb08ee1c143be8def890e3a723becebb090a11dc3828e4f0ad237bc31884871d92190c3be8e710656) (ReplayFast.packedGroup 6 0x5d1eba3828f05363f62ba6c03d007e410a8ffd22523fe0f847bb566fa6f24572ae5c76f2b9659baae8c76f2ba14de6ba6829326f15d367da829921295d2e8598ffb052244b2847c2990542423ab99d73305320a7c7824edd9dba0f74772520d87c60f7c906574989520f42a84c09d2a115d1e84882951f5d4aa602e92a8a5ef15dc97b50ed8aee43b2ba2c56f246d5d0e2b9856d21d55d062b785750af647daad0c36f2b415cfe0199286ae7b18dc9434f3d81ea03dc79e573b8c72199ab9cc6370ccd217e42f8404a59f084c9675737a32a3d0c1f191a68a13142479857359e9247241f191b4ae673b541498ed0ae630a448b255819dce560478c48b78aea00c445b8240ae5f43248a3828f2375482611b92088cc318dc330572d80763bcab95c57504815ca62b992a6ae4f016c02c9110ae4b1dbcab5572382723c7ab90c231048a00a2b8fc83710264f52b8ed001053e42f289dd00322760a4485f571ba04e472c14a915cae3309cc9ea5717ace216fcab557158b7e18b2986c19109ca4c326a7c6911a9d52fe2bd94beae2759bc997d32f0c515c4613982b6a0270f7c809570f85fa0cd2b86c13f05f15c2e10b95ccad6719ec36b55058b325412164d6ab05914ba697d96b325d11f4e36f818f0fa55c2636e819109ce1332b83c7570342598c1a847d38fa61c52934d28324d24ef2b82c5851d895c0e0cf935aae03441441e56ff80ba094ab7ec13f03c95bee09f96aca4fb1d9493e56f98a3a1a4494e56f78f8622f2b7ac0d1019e33aa987c34f1d494826b3180288ebf1d7c904930f04b156de3b686912b6d5bce8f8920707be3dfab65c2c52d960d321e0c05d07815bc60208090abef1da4afb56ef879a01c23cdc79b01095bb63488b16add70f1c03856e983f60c72af8c6392be14dfe274937eacc71d7c0829662adcf15642af8620a5770ddc95d55258b560f6226fd52509bd5b9632582d4a41301ac9044d518d221a4c6a85495abae5252b71cd271a46138c69056e18b025a9ab6fc02105ad5b4e2d583d0859f575c16741c5842607126a7c6931a9d48263ab875f0ea25b4a8fad20907be47d2965c64b25955b76050809f04155b6e02680c6adb3042419f82d0adaf17ac14444b187f212c41ec56d58156082ab69d2ed04b15ae692796b900515b4610d813125de078404580870332066c0148231046e0bbab67c1512d8d5b3615e9288ad97080418d56c989f6135a95dc519257654e2b63c4e503222182b62c39529522a2a9c0d4a91a7e4e02b61c32119614ce6274933929395b062f58286ad7f012c2c956bd87ea10b2b5dc7570ea21cd42158736ad7304940c4446b88d6195ab5bc0cf189d5ad62aa855b0c4158361a5960d06995ace0d2828888cf119c20584d6ad6301240a156af8bc61832b56c51103c95aae119823706315aa62f580fcad4f168c2e9550f8c3e543ab52c2cd06994c6698c817493a70e541c889d3107a26f24f6c237072a19542b2495392a6255c2b249e993d227b42b249df93b6277c2b2444181a21102b51c0e104155a8628084dca59f4b3c296531b842e052c98d569f81b611060a884408fa71f4c0e0569d906a1f5aaeac0732ba94dfe9bf94b888830ebc34d8440ad2f5a5c261569ba34e466c1ee9194ad3303dc40f569788c620f2b4ac50526d51e0e3c180c0ad2720cc9df5691867a0a1ab47c7b510715a363b68532ad170074070531ba63614b2b44c2c51fa114268ad83e32281058e0b1831e844b08942845687841e1d942748717a6fe1c5ab42c15109295a0e653832118e54bf697e852ea59f4a6c967568186c60b6417a567fa04a1af4814567d9dbe40941f19008acf71d443ad86d690db214c128444190da1102b3cd5a321b559de10b961caceb452c1ee9140ab1356248f855a3ab46430a185c14b0615020e041877f8f021dfab39c213267b0d5499e48258eda085c41256718ede14cab37c76f0a5559b698183f8acd73c4486183e321b559a62cb9504accf00fc90a56658d260c84363561d8ede587429956638212082a8d7c70d0e1246bab30c6fd115d1e1623184c2878316841e0417982f21e14361565f82c60c72b2ec01d0121210e42188d2acb73df491883e1240959661ef914ea4173e348fb83df241509462d08250acaf46547a183df233559568a0914b07be3cc2b1cc1092c71507e0c8941f28a9594eb1e84dc838b13a4941929b03894e569ca8398aca31b5c261564f8a1a2aa41908afeac9b143468683211735592e8758f1907c64322b12c0a12c4959260238090ac8f018425156458eda56dab21c5010e651e5e349879727e158b6788962d218559060a6814b1aa158fe7b58f8f07ba3d82b1ec1a9033e0dd2b1dc06d093e0f5ab1cc33f05ad58de349814b253958d63b69633842e14ca06cc01101b158c6aa69046ac5f1e843ff56258396031a940c0492c49214e3fa88532501585e0099616ac5b0f7c866562b805e3c2ab14c4a71935589e08082d4a3c30f841f191e0a5771b9495d562583ae050c01080c6ac47496463155b7ab6e14ca3f8c7a70fe1588634986c6a5434a841ce561f9dfa14cab0ec8a12c37233c3125619aa92047ab0bc01b01214eb60a693acac2b01941ea56138c7203d41615611823e0034060560f81ea4aaa472c8e50d8558360558288abbb2afc56f835915d955162b69544a56b)) (q (ReplayFast.packedGroup 6 0x5e3a89bc35929711d061d78741271543a610081fb03c11cf639e91d3226e0a4c85d473da2c61cf48745163851e0a748b1583184e660b2c17c19f287147761f091dcb05b50049ce93d48253066409481e0b05708741b681e0a92f085c93e9497061560a62d786ad29dd609e274821326455d963b89764b04b02b420c44d589aa122ac11c5e30bca1d82a43c14b0642521ab51d6dd2d455d0e44294b0aa2b152ca8a57418a02177a20bc0dd082d4326ba09743219215a486346778cd619dc2b255658eea5592c10c289050a17bc1a6581f8b5e1a841ec581d83ae5ac2c0dc09f089d35be1968d6f0501105e20b844ea8935124bc7568d84325a32160c63905814c4e989811a82c71ab40b1470587c61c14af7552faa5e559ac0cc2212331116602d838d0bba1dec22c94dc8b6716cc7e88258b02f02bc2f88288b02b15542a685d2b0271f0408d47d582961f54185500f852e181c80792ccb023063c1ac81c2a83f139ca0f57df8eee5f7ab80d7011fa14f6e29293dab01f193c16c57af831e0cd2a72c63701ee53920d1c1a308d2136219fc33f05b155de2bc9576ab871614ae155798a7655e2076c0432f5d039e07381ed01d960361bc814b0fb15b3e32e85fb0e1d500e100834c899f14bca0184cead4b17fcbb4565f8eda5b3aafbc6f12d494cbe30d95f6a5231bb43fe51d9a65e14c289ed1d9053244f2282c77727b1078e0cf965f0a0a4a4421181e2adab0a1405396d4b017185cc04c76f2ad65e3a9f2c76f27c94e9e10893a6b00f142c47b580584c252eabd5c0fb2f55600e2b7823c9fc340dc35e903a8b9b17242e685649f7b3ef41478fe0b00310bcbc38436afff0a847d552378ae615b42bb9236a1db15b487657fd8b7e48c2bfdc5530a96174abfcc6a306355fde1638316a28f4fcc0ee4fad9f5a451c864829120195fd601a81b501815a7e30d969eafe7176c30357f187324c2ca9f42c18b320bf42e388b524de2064129800b05815fbe9ee94e0a55308ac95455418af25504b9c57ed8afa183238bc7690e2d5fae31b8460911f13a4109931e9107033ca30467d911e220a336c67d0cda159299dc21326755fa62d383d0afcf1404a1757d9834e5f62bf2c2e306995f8ebe897c309b95f56bea8450a58f52dc01d80f5258d5f86205842cafbf08841c157dd8c3e0f2c22857c387261614be157db8ea2112abecc1a300515b2620896c88f2f0c843cb57d7878a187c22857d5840e128aa08c44b089a1d5ca08538d83524e32be9c5f508615f4637786f30ac95f3e2bc870b2e715f362bb960aaf97169c22857c985b64982be3c04b018d5f162f285e709ad5f0e2f3856490fb21f446f54f187e253c2204c51f0a3602742f084089123147c28d851d0a3236b41e18d9a8803100444897b8af8314fc2e057bf87e25ef6021818501215eee14e92b28807147c28d840288b718dc28d851d08b5548e28d851d0c6e5ee4a91845aaf73146c28c97b8af6f146c28e86372f6e0e82bdcc70709d55ede992845aaf6b027c052844e8803147c28d85d908010ee628f851d0771100e04c8402af6706dc276445d8a36147407b845caf63100c448c6b311215ebe0818028af5b07d404d828103261deabd5c64305815ea62ec8406abd3166402c88472bd249bca2d57a780a216349304c07ace2301c24b46038e1215c4301575d81b65d72bd2c6a30ec1533603794ccaf471a8436b523ba4760962b2cc3e32cb144fe89f914507c23cb2a66c5b307a9515e1a194568ca3193c169464d8af25332323c6510c9a1d82322c6470c8a1d82bd0c21106b602f40e144678dde119a9dbc211276d4cae06d932aaf3f228ca4f579d8afa174abcdc69f0d3a1592bccc7470e215e5e2f493f8af2b1ddcbc857938c2a18aab7bd6f7023d5e461b693d8a8b30854a2c56b38eea5acabc7c76f293d5e363b5949f113e228447488cf0d7e1d24316578b85d256a2bc4c36928f904ee09d80c503c95e1e2f38418ada70f44b6997858b5e1d82bc1d5fb0ba5336e30a861719b55e0630b9714901b185c15d880d2e295dfe30b862b101a0aeab8ac76b2e295df6139975eaebb186ca59975d05755d6ebad9078a9b300eca6c577b84da0622bbcc393071e15742a7860d08595daebb5844aaeef185c4575775826607824e2c9c5139200a2bb9c64b05b15dc62a485530c195dbe14b90bc88831854220576d87a25dae1eb8069089d5da6108835b017a507abb3c5e50c195d9633c86d6aec7144c39d57178ed65c5abb0c6850e755d7e9ea94b32ebb216c40a4e5d9cba3aea090c57b1d91046e09080050235565e3b79596aeb741941ee906eaeb336ec6e484e71875550e0179542ae8715ecba157298bea5ca2965c2e325950c2e190830aa72f186c9cb54bd8d4a52f2b4ac0311149597e3759694a9771ab4b2f415d82ba52eaa3dc6f328f517161f085c48877147c21d47fb87221fea21fc51f087d0ed61c483b48f0f052c3c3564780ca591ab92d7252ce15d5e177872d05e95cc66c68d8709ca308ab37c29f21194de63b6852ea633085c98c513b9f4e44ea7ecd3792cde409c14890dc9f5b3eb414f829921213eb67ec82931f5d3e9e7d38faca11f43acb9890369f4f0a8414b829d1f4d3eb68478fad05263f5a847c29f211d5d562d18620aea70a2c217575189d6224c425574f852244d29fec57b27f9) (q (ReplayFast.packedGroup 6 0x13eca0f4957804a157414481bf1162614c10e895707064af43b1874d28fa26e44fa8a2d144e28c451c827309c6185c2ff924a92af15842a781bf0d12255c1c7839503b660ea4abc38f07266162458c0250aba0d4c14489b906ae0d6c513897f28fa1d349ec450b9162142c2ae854f071e0e4cc36860d08612506c1e85610a9e15742ab89df12765a944cd48b18a1606fc2a7801924c200942ae838f072612ecaf388b10902183406384349163007c2ab981904b209ba285c5610a9e06fc3448133071e0e544f841bf837e12dc45881bf0976142c09c80250aba08844ab8a05070625043a687510512258cc29978931061da428c949f113622844518833119e25844c98a1114ba2a140cb83572775264e9f285ff1432295431449618ac2153c2ae855713d225844f34963804a157414487690a320e441c9839512c6527c9c69373069e226c44e88a1307a264c229818b1e3e1f3492a80732f42273c0754a0592ae0db41b1896392c6267c5088a5d13ce09cc93449638ed214642b0854f0aba155cb38889d1142228c46e88cf12c627a44e086df12c1258e3b485ff121225ec4fe84e9226d255e10c8941928224c4c24893f123616fc2ff97129163142c4588219129122c60df84bb14e22a842858a21153a185cb8b450b837e12ec548850b14d222c44cd8a970eca0e3c1c88a8f2bce2824ad28073127608444d2928c916316fc547450b952e2a443b281bf02720e3c1ca98531502146c36e8511091612ec32c8a69151e258cc40987f0b7e56fa0dfc1bf0a16255c4cd85111161258e1c883950d221a4cc2748b1837e142c4ab899b027e29e4547987f152e2a443b2988112c60e3c1ca982f0916129c540865914f6281436e86911162241c47488170d860c845238a0930565e4410082030e9e490418e8a7304964caa53cca8f30fe2a5c548876531020e3c1c8839514d216fc288982f0916130c5408659107a146c36e95bf0d26291a285c4b312ae007c1c780190722579c048850b2b4a2632285c50b2ef1298e3b387651531295650885bf13fd29061b49432940b147428d8a78935316fc3cb4957837e255c54b85072ef1255e0df895712c62a4449d89a5135261fc54749a98eca083cc28988107220e4c1ca89a9150213eca1c84d7031608043aa86d909465be453d49a98eca083cc28988107220e5428d86dd032207dcb1b88b3148e1a44c2649a5819e28224abc1ad004a0064063838f0726141c21741bf92ae06fc52089a514c613a43b482130a5e226c4198a7d150e281499c8111135229549df89d693530d8c4d48a45292e0af417949a986c626a299cc4e90ed2084c297889d0f9a227c3e28391072a4bfc52a933902ee56d40a59886a6730d8c1908a45058a500c12d82f0a5ff0d6497f4a7d89d21da4109852f113a1f341c78393072a13ec245943909ae04440c581f90e9a62240e04a63832213a43b482130a5e227446e87cd14c60d6ca3b97a1127d298e27487690322246c4e9c2130a5e229c28c89b106f6033c430980d029a274a4b0c9b106f6185cc4588b292af06fc52084e90ed2084c297889d0f9a269453e89610dba064453189572619298e531895786b6255a531c7690426298c99c4a7d871e0e4c1ca938d09f6257c2458359031e04440e04a63816613a43b482130a5e227446e838f072606d4be98714948326941c7839514c629044a74a63842e2694531891712f625dc9f2899e94c70e3c1ca8a41827e27c6288848a932f290403f892a837f06fc4cb987a93530b14179499787260e544cb8191031e2a2c9c68a62932f25bc10b8aa10eda06fc270852f113625bc4f882170a3228841bd8996837f25bc55089a5071e0e542458111027e58d444e87cd037e26a24f8c391072a05340a58a7c93530e3c1c9842e837f26a4b628217016627c40df577781a24ad2b62c18b032250e454549f1816626a429484e5307a5b14a1c8a63031627c41aa81bc934b11fcbbc49979292033c3c74993934a25ec4cb899f13260dec36e9776b11b07e41a7588b8d221a4c4e9499387220e543488693132562261a98382b10b0d24c42834ab10f29e441e8a44b10b07e43a683828587190c16158838dbe1b7452a588186f62822c3fc617141161f609c82eeb0f7144428789a8afb75f6c1c15879a16a44bc1488ffcb0ef026414885e1050161d61bd89f4b0e71a8c18c481da4de5bfa161c0fb065a0b0c40e92ccb0e31acc423960ab0df60e4bc75535aa6a2382c36c02528bd61ae46c84d6b0d31da4b6358678ed24ce2a01c2c506320c5c3aa9402b0cb57a4af752a1a5420212ab5c76f2f1e1854ab556ff8b425bfac31c2e92b360792c30c7550e6929f6526883d14f9612627084e909c661224e7c9cf01b626c2c2fc37906f627e2c2ec0cf30b7086407458598a2210ba9fdc21927f614bac2bc3572875610e10c95d0b07b60f4c2189a8b0ab143c216585389fe60baa0fca3d145a1d9c2ff835b283d5a965478a9715021d9cb52585187220e540a5814d309f291cc26c83d14f5612e2ff94b8b093245cc178936b08f17fcba55845843a0dc49735843b0862a5a4c9c985107a264ac21c4e51515610630a95ccb07f1a64941583db07a139c2748a80b07b266c2718996b077075c245583991424954a00583785425002c1ac0c7085d60ce068938b843203ac8b1d2551142) (ReplayFast.packedGroup 6 0x5882404c69302961f1441188e902ee0c2c361811129310aa60cb86e506720aa440488368fe70f7c2bb871580660bf4b7f87f5109e0e7a2f0c49926c915861a683490abb17bc07e45578d961b443b0454f9b2230842738d84872b60a49ba438f807a0e3a1c9c69f0b690e3eaca839e870b168495443519ffe471c0db905c82df08dc11a86f706a100962748714803f007c7a283e12371007e1ef83dd1e9d006600f801902de15842a7855d0aae12d44ef401f92fe006400f89c8803305bc25c801902de0e14012893113fe4f9c3f94385871e0e142f08394871f00640b784bf257a2574489895b2f2a0d8c4a793a712bd00964b0816f0eee006401283850ede085cb3888a124aa233c1c78993124e0e4cae6862d129217d42db836f0cf66184b5947918aee0e7a1cac01912b64f9c489439184324f121c7c21900fe50c49d7401f803200941c783911362246c067980b2f1e08642db88a124aa03ac1ca83e123210066458882b003201fc49f40199162059c4bf801f003202443c848b182de12f44b4482b92fe29ba3c8c0251e850e56012839107be0f8c8ce4393932661242ff95ca804b1784012438582de1ddc1c98395070a4e344f889fd1281009601285610a9e15742ab8953004a25a4489895b0f22257c9d39331129e61144b74791804a25a40b7891312b6033c30b877713e227f44b79429129d178625e816e804b25fc01243858ac2153c2ae855714b224ec50489df151e4e9c998899b308a2a5a0dfc617126d009e06893a0804b245c1c88395116224ac41e8027004a293c49889ff14ca25dc10a80cf0a3a05349f64025804e0e441ca892b05f6009448b855d051a007c00c8167012205bc1c2838f072606fc369826304d220ac7908f591ea63d547968f0b1ec208ac02e85a104a618dc2f085790f2120ae1c8882b1ed63c6c793891f2dfd20ae0b786b107220e542bb882b0cca14fc31b8f251eca3c4c02e8253123f556caac482b91ae238493787eb2aae3c0cb7f8f0c837f0e441c7801f0032059c0df42b5ae66560203ec82b0fc5009e013891f00fe27fa013c07d003e00640b38091004e01fc01289170aba0a3449782b504e6246a4bdc7570e6d0ad6131838f0722596489f417387c6453a013c07d049605b40b98391072a24ac41e89171162293c4988a65019e14744bb81f7102a009c00f802500320ad413989c492ef065c0c78a6730a6263203ec16f12561a8c48b801f0032059c0488561004e61cc16b807d00fe27fc4bb826f05c61ddc36b49778b6e29bcc0587f3896a29a203ec91702de24acc39817105f600942ae828d125e24c448f807d1236158401382d70a9e0e441ca827312ee1fcc826914d05ca51bc16e9153212644cc1ab95408fe705bc35896ff0fe620b41924977871e0e444c4492b804a245c2ae828d003e00640b380910ac2009c1c7855707220b6412c892b12ee24bc498891f123609cc4c2897b05fa262687b83df21f125ee1c7839122460f7c8904977922e24ac0b7801f0aae0964013856105b200640b38091004a25dc4fa89ff2f2a01fc4bd80c7132e26c24bbc215122e24ac0a5816f003e155c12c80270ac20b64012855d051a00640b3809112ee01fc5278a292f2a263406389c904e602f47e982fd1f8125de0b78777004a157414688b1130a25dcbc88a2704e626e24bbc0250032031c4bb89891382265e05e8ed305fa3b5a4bbc0cf04e625dc0c789971bb24fb24cbc0cf05fa377c9f649859e520bf478e492b803e00942ae828d0032059c0488a3f132e24ac4fc89a5130a031c4de8273017a3b524d2c54f0aba611452689bd0c1a292413985ff1e6925fe25c816e92c312d40b7493784960aea48bc39507264e34195816f0eee27c44fe897f257a0e0cc1e820d122e275c4b089a5129224dc49d93c1113a246c49f88dd06b651da4d2c1ef257a033c4d28a210ed2274c9c78a1093af05bc3bb838303f627f42a780250aba0e3c00c83930d4628b413186d7018e183423f843492c327c40b7877713fa25fc1ca8393271a4af4c1e89170ac2153c2ae855730be25840a589d712765a944ef49d7872a0e4c9c6832b1462275c54596c70ede2a724ebd86913ae4e3c5424a31929261a449b496192c2291a516c6a3063925860b78a4d148a61a4254814d1485245e48b92bd133625844bb497f872a0e4c9c689f102de1ddc4fe836312fd2866067937d2f4128163b480cf2d8d25fe4bf820f1372249c51c80bd283d27f61b293d893e305bc3bb80250aba1bb41b3838303f20a241a749e980664a8249bc393072a24dc9c6892e93cf16fcc0549cf8eaa1cda3bfc77f010926a63b589a8933f052c190941527e1264e30b891e92c73d6c7b383dd1f0d142e10a80e882df05bc012838f00320e4c287850b306925864cf93e712f5144e289848a92af0d9c97348b186ee0dec4fe46898a1e122a285d84502dd06fe04895a482df06fc51e81bf13720e3c2b0854f037e1a241ca80190a16009c4ab814309161384012855d051222c4930839302de0dd49c6860d12c6257453189610a19258e0df85ff14712586c3a89f5147225fc5168617041e146c36e9455283e23d447e80b3115e233cba586b70c4d05be1c785610a9e06fc34483950032142c01389570286122c012855d051222c49308a390c1a17fc89d918d20be02cc4ae897f02de))))) (q (q (q (ReplayFast.packedGroup 6 0x6490442c980320b224fcc0192e4127de00c949493eb0064b5c49f380325b424f8c0192a1d275e00c92028247006409141278032049a4e9c0192889272600c92b6938b00649c949c180324ab24dec019252926ee00c92509373006492749b18032494a014c0190051159600c8564935b16fca5a46258c4a1d2435f465f91f2554432f49a585260a7c7e0499b9f4a0a648404997a1fa0a447e749938a224d324b0c21312c116ce109986680df01bc2d9498d8dd6590a167c563059d0cfe084833e93131bacb504985806e55da4bfc57b21d925e62b7859492ef1ddc7e1415b82b65fda233c4fb08cd25be0519456882f187420b496d86f258da3e9c3590fa525a610992fc92c31da49bf4787845e1e1a167c6a7059d256630a9676926f083c93e475f8b5a1d7a48ec32127e1202606f96ea897f04c4512827313690e460cb934884f309e4c228808855b1dbc1c84279a57a09e411b823510124bec49b8809046e08c44b04279897e276c28c8973042608dc11a880925f626fc0c7891d02620dec118823304f2420c85082af055a278c3b7830712b226ea468c4e511a109e625f8973123a008c00b80c70262246406789db0a32084c11b823510124bec4df818f04f21bec4f1876f12b226ec4b4896d2efe15d49af496d92b226ec40487750ede04c430b80cf0a3208dc11a92fb137e0dec183896d060245a24b6c76f0a321e3c0fb889b119220e4298862b066e13842fa86d90e7125a609880cf06f608dc1198fc71fca0c14a3044bf923a08dc11a880925f604c4011801704e6295c25f89690522031c7ff4969897e08c485c44bf846e08d440492fb026209cc4c38213126e0a5414b84bf14be1db449693c514b5247648e8809026224644b989db13c64ae430b876f102a4a7c45188c90a6254e431584e113aa17d437587fc923b08dc11a880925f6247452b8237046a202497d81310462008c00b80c7125a3e9c4948a5a92c31a14178491d846a04c41188023002e031c7d3891d133224544ce89298c2e1dbc9fa92b8923b08dc119823506aa43d488f8fd7017a256449482fd123a248a4afc96109d2257a4b0c99509c626624afc4e714fd250619b8941067125760cf84ff26b5256e10d9774901308c411b880912770bc424382ee9013202451a8131046e08d4491893b0e9a0d2c5129331136924ee95e8a2f27b225f49c789b4901325144ac8a4b1536202449d8a3a92b308dc119895386320c5c3a7894f83f60e0a404c96d042a253c54f8131019e254c530880913dd254e3b581310c2e0dec11b823502de0d2c1a48a890db2062c28d9636901325b44a78a9f064208543b58131046209cc95c8811101228ea4a7c4bf1475252610e93ee928309e42cf493f84424b9a49dc237046261f225fc237046212fa49bc9b5144a0d544be4931874610d2497c8cf24aa08c41198615250a18b4495c073124f16dc137491f8c2a1dbc10c9332923708dc1198145060a239e18b89ba860f0ccc182830725391b0691690d90526456225fc67f05e10bdeba78ffe82c71bac39b4131935a058c4fb813112b20bdc11880230abe08cc11a891b142a1a4c190892b13e60dbc1b684bf143a1d9448f88e70d8216dc1378d2b141a517cc23491f925627cc1b78a1d123e27ec36f892705ee2374497492b82c627dc098895912362854190892713e6247611b82310aa2157c11a82f1214a449c34282930c1a463248dc16313ee249c11b80230466005c3bb891d12364f644bc80c7017a3f1c7f782fd1fc9246e48e8233141a058c4fb82370aa2008c2af8017123627cc1b79795143a18344bc80c70bfe02f47e782fd1fd9246e4f98231141a1544011855f046a005c1b79795143a18340639846897f04c44ac836f06da287448d897882c708dc1198163140661cc18c83170d161d3c3ad81fb040e0e0c25f8a1d06de27ca25fca15124e0bdc48f89fb0dbe1d9450684bf0e2226b225fc13112b2147448f89fb06ee23ec47a8885115e52c430a83ad08a22802098c237046604c497c89f68263249c17b891f13f624ac4f992e3026228744bc89ad0dbe063c48e84bf0fa223fc497ca0d0e231d9c2ff8710897f02f4a4e84bf140d24ae4f9813112f2247c4fd92e3143a1b7c50a8a0d0ed6249c17b82310aa2157c11989ad0c1a17fc38888f51066529c495908905fa42ca495c927142a28343b582f7123e27ec9718a1d0dbe26b42ff871111ea20cc47d88e90aa2157c30681310d2624ac3614131846e08c4098836d05dd24ae4d6891f13f6008c119801712f2529c9de82fd0522031c7e7492786a6247c4fd8237046227cc17882ef0d0a28741ac892a85ef249c1a98659123e27ec11b823113e60bdc4d68355125704fc4bc492793e6249c4bc8659046e08c41b6813f05ed249e32c82370462249c50e89f306de0bc2493c91f13f624ac4938959041e24c408889ad126e4bfc3e888ff125e283249bc4e9096a281a498c659046e08c417a89f2924f24ac37d8659124d24be3b3984a924f5f7c48f81ad06ea08dc11889269257196411b823113e6246c4ac892782720bd248dc92709d2246a493c20f142a247c4fd823704620bd408892ff0f9a227493e891a923f08dc11a89f306c6621248dcd43140d05be0d4816e922f102ca104913842649f21a6c7550e9e0d8ca03834c91630d94ac1482b8eda) (ReplayFast.packedGroup 6 0xd8c530416f804e27bc13c816f031e0cd61b689a682df04c413980cf046a0c0472b813106f608dc11981f7028a05bc18b8a4a82df08cc11a816f05fe0c148794301826209cc13c8353102a20e40e0c2b90e8e4eea0b7c27906a604c41bd8237046608d419a90f1107207dc180911c804f009c49e89190bfe1d9c0988617124609e41a9836306da24b4303943a804f009c13c8353026205bc1b68365146a26d451284bf0bfe0e444948a2b09ea28ba0b7c02704f204c4303816f06c607043b389e3133a296c10880bd277e506cc0841c18262070432084f50aa2167c4ce8a5b151a02f49df941b2ce5167e13c83530262185c2ff934f2876295a2a8c131019e158c11885510abe08cc2ac89e313be185cac8892b1441070609880cf04f20d4c1bd851b0dba1a544f18973137e185c10881910b3e4a240e0929f0f1e246c31e41c184f20d4c11b82310f9607022cfc27906a608dc118883910661f440e0c8f503824b44088859e8d2b04c434a8a45032217fcbd08a5b2d261f2a34ac27906a604c44ce8391130d190613c835302622a0c52989d50c2e17fca1d416f8df609e451a89b506ea25f43b385ff02de291451546078046005c06386fb004e15442af84e111ee257c205860d0865167e32c82f489974fdc41c44c9817a518a22cc3d72b490ff63da80e886731e94a704309853243ba113c0cf1441009e52a83090d2a512452a83390d2a1cfc18482190262185c9a194ad0b3e1904ae681310e960ff41ff838b019e089c01385311442542c9dc889b005a016c2b48597111a181c93888bf0dc25eb422c84cc804f04c43a5821909ca13242658027280249544509670804f0e2c10c8131019e1dbc28c861704f20d4c1bd980b2ce2009c2b4889b005a016c94f8833115e54bc4a082ba8e970ffc10c80cf0ede185c95c982d102a4a7c45187b5119254e407594c30c5a00b42b495308c830c2434a8a5527ce04c22cfc69514aa0ce439f934306120864098876f0c2e1bfc40a88d32572530c31685690b3e53b4320886527c22254277852e8b3f04c40678617102a0aeca56805d25724d0c04e876f11a6530c31685690716167c320d7f324e653b22cfc1ad0262185c3b788d30c5a15a42ed8815057614641bd82370462008c113801705320a4c06392791f5219042cf88b28e7f09e40988a7706e20d9c4e5898f274e294237fc8a32f1d1a5619c8a55061209e40988933128a0dc41b38915123224b4109827327aa2054451967086732954184869502620ce448a92831142233c48489188d2b0c2410c8a5502621a5434bc6172b991a562ff89cb0d2a08643b79283125e228234ac5ff0262185c067876f13961cfc9ab8131019e185c10c873f102a0aec95c85f70bf617fc3b785190d2a21cc3db80eb01d20164488874a8d2b04c406786170e7e205415d92b90bee17ec2ff876f0a320dec1139343295a0e2c04e805d30660f843a594012a161eb427186ff115e49e434b869510a51d2e41c827906a604c41bd8227005a54bca7086df0f4a22ccbd689408e7f17dc2ff821911461ed442d94a301d603a4016934301321fb2184c73f061229543a5827902622a544cc8365149a276a3a5c73f14aa0c24c0389a704f204c44b99331130e0d8c4be473f82621cfc0678a5506125b9c13c835306e20d9c3ba8999131e25cc4c38521072209cc4ca975f25721bac27b83fb102a1d8426b885b09362644259933513151cfe1848a5504f2245419c837112890ce613c813106ca293c48c430994aa297c1848933127224b448c818f0262185c13c8353266209cc4a2975f27aa1dcc1fd880f253e20d446483390e7e1b64372862b126a17d427b93a909ad0c2652f8a550422299418480bd14910c265328a5514be272c4f787670a3e26fc36f818f042204c4067861706f608dc119892f106e1f6c3a594a7028a0c244734a6594aa297c1088131019e299407487ad253e4ae413c836f097d299605e822513b5298e0a5814d10a5297e52f827914c60d8c51d4a6386ce09e252fc16f14aa297c0988a550c2e033ca14827906c626d252fc76704f20d4c098893512321b7427385ff18d529763e697a094b309ccb8f93be94ab295449e8a59133a04c453a8a8d04f2297454d876906ca278c52d827327aa5e7c40a4a5d86e209e252cc93d14aa2a3453a8a59153609e4098836713c6296c05e983094b3519405e89e294ab601c52a8a9b127a2674108813104f20d4c51a8a59150605bc52d86df031e278c05e93bb2d1e4f0a52cc93d133a064436e84e704f20d4c098836313c6296c05e93bb252620e252ac93d300e26741088a7504f204c44f180bd27861eb494f93d504e60d9c52d4a4fa66224b2526d33114ad292609893c3273e1ed453088d31211291e03695d8948b139cbb44a438eea568251fca0303bd28f610d8f1f03b9078e10e877506e2078a51cc0df005128c6287873a9453508c4e44a2789fe256e0cf895a899f064410984ce9443086497247dd8af254d4a9f40018002002c08e43bd8fba0ef250ed4a908424e3250ac6dd09c622bc44d93c091ab085403f885791aa5c52429c8532dfd16ae2d597848cef215c1284019803219da076c01901d9173600c85cc8cdb00643364a1180325f8a506c0192fa1282600c97d8940f00648a34a0380324fca500c0192f3527fe00c939893f7)) (q (ReplayFast.packedGroup 6 0x21472487ec891f04442a043af83fe0824039818902620e7473f891509063a5a102c1ff041201cc088818902621d7422a839d040a1504bb2867f29a10816098811103fe0824039818908aa0e7472e83db07460814a558e74840b04c475d811103fe0824039818908aa0e7472e8059005e0f6c0428799045603dc1c6877b074608142638527091e53fc48a8e2b1ca2025c1d78dfe8a8307fc10480730312148429284c28a4f04c473c891509063a3a102c2090262397412581ff022206242708521040a148c13783af03be522c3428b96875f162c270852103fe0814291804b2f160784ace9260873b04c427087530a4214943ae86d72942130a098c4e1041207fc10285230262121413681890a4e0ebc214841b03be0e742a089db1d5a381426389a68a8309b46f643af84da04c4242874b075e1d646f843af8a4e04c4241848504da1d2c4e58541075e197c4ed8e1e8cbf149c31b852102620e8c29281ff04121214136818909861ac46f4848f083a377432f8dd093b705c473e49cb9d0628d471147599c4205c4740474b8262120c3a9875909c21ccc3a585418a821c1c75f474b82621384102848503fe1484104826d0312148ca4581df083a149c7668bc28a4f04c42398eb0875f04c424187530eb213842fa8733090a0e8c4be85250a46149c2638d9f1b1636bc1d78ea91c3618dc765887d1209160e1338e308a8304c42418ec2873b1504098425f8d6621d472d413182623a52013c02709d2138c6004131923638c4135891b1cfa1d2c24389db026238dc6f9858304be0f7c0198e4d0736211c93796ff05fa51bc73841319236272c2bb891b0e9611dc4ed89ef1bb6391c71283df00660e7431b8131109a392c463958d2e721c2c71e49ef8aee246c73e89db04d224e46eb83df00660e74a559287108e0c8440e49cb84be38c23a5c9db09c21d2c24589ef145e39f451d803d2b4e09945248e711c9a0bf44e592150af609ac71b4a49ab4e15dc248826b128a389a248cfc5108e206407a84909477569c1328e171c463854709857705fa272cb33826b1c1d28be4f7820909c21d2c24595a713b614940ff8523031228845178e171c46375470a85770c720f7c90a8131250e211c428884d1c4220643d188c70cce1bec51d92ab01de11bc2ad97ec94770c84a8d4a2f9cfa0cd6ad385210a4a148c19a80ef01ea11bc6f08e710c620f7c0b885771f8a4c4c42681ad118e53eca454335945e0cd43dc8847023a3f1451ac1711be528be6f08e71124705c4491433590320cd4248c639145e583a19acdf307be05c42488334945f15dc7e28923109a0c84a6749ef89c21d2c24595a713b60e2429185271cea386474e8e67045e03d431c8a2f13de379402d8171255e047419587b90f821dec46f8093120a3a6cbc38e8f013202746ff97971ca127be07a8e7513b6099471f85a100ba0bf4955881b24ba094a3a5c9ef0e9628be70c803b04d238aa3a5c03d007e1d2a510ca21007a00cc6ea4a219c3200bc6f249ef9d2a27bc48d8a209457145c0778e6d05be0b52510c6d308ea14842928e331c1e03dc51584c302ce04743df884d144128ae71483db07ee0e6c6eb885102e2557a512c2932fe51cfe28b811b01ee1cfa511ce332a5a383a510d2150af638c24f7c75303fe278e1c1893589c2148c293978b1269277e27087590ea6148429181ad036e522c33889df0e72538c6fe49dfaf164b0c21b49db92fa39dc74689db1c5a277c24384750da6386c751803d01ee278c248897d1c3600f4290852507360f6c261826b25e1278e4be85210a4a059c0b884c307ee379a4efc97d13b638b47468e7709c23aa42bb89df0916386cad38fc51cd2211c42680f50c72206446389232c1e0c8433249df8aee25f423b8ea30c6e277c90a8131109a3a9c463958d2e721c2c74249df92fa00cc1358de693b725f448d8e8c93ab0bf4bd549cb903a211a4dfc2fd2dfd26d60218142934f06dc5b2499da84e36224ccc56d1be9265601e811f257e0e6a4c8c5cb0ac9262e4c58c64931f179cbf6498b98ce138c6364987af520034bf5497d8a4a149c1f797e892e715e4b9d49398c6e18e449c8e3292bf14942918e6f25463b1a4a7c6670a8a4aca4a2d667274a556249ec3a3007650f412094db0fce059c46384730a421494a948e069273569c7134935b00210dc00995c292672b5c56784e315a124be2c5864b125b0b5400a9260925715b401e921492533784af78e6692473f1401e84909237556448cc57b274a599a48acebb30ca3972488c6150ede4d0c94b862a91eb015c3bf48e781a218549c8485bad3a4eea41bc13f30551fb602c8e408f4b0534ad9474b84d2383a39fc1b91d151b860138d408d2b15ac2b78e3689ab569c73344d389a61352320c69b2d09181e1a696cb06361d344a7459f8eee253cbfc45518c12182c50044bf85d25f921d0c215061a54f40744335807a0e6a180c6390ae21c242ed866711ae07d440c8d6e824f037406f812685ff0404c0e416f82e25392098c5770e0e1e241d040279806139c69b401784f2009c00b894506de248a011c7e12e55005e013813106f609e411b8023046608d400b80cf02de26d451d836706e212fc512897d018e063c10880bd06023f4c6fb81f71faa051417f8317144505be13c836f004e09e40b78211066905be013827902de) (q (ReplayFast.packedGroup 6 0x3543fd469581aa5202083c0d5020d199e06a89c48cbf03549eb458381aa4ac2293c0d51fcd149606a92ec8a4703544e044d581aa1f1a004c0d50011115e06a876084170354105427781aa291c1ea426b81aa08cc38c87210c124bb42b2413181e606bc08f40d58262035413584571c61035606a82772bbe3aea22bc91b01a909de098858327fa0352104c0f50f15035606a8eb708fa3a52098cded01aa3adc23e813104123aec74a848f1c61082671880d51d6e11f474a897d27fa0f7c7504131826239f20ffc63905fa583c13b953e8263082426a813101aa3adc3a981ff0eba148c1c1836306a60b9c16d826904b63aec36b8dfb1c8a115c29289cb02e2378423e84911bc9149655d8b8f17822dfc5d483911795115e09880d51d6e1af423e8df330ca3a72104c4d5026208243a9875d04d2096c75d86d708ae0c7472297a70a1a593451086bd0b7e16f46f98e9d2bd20e7a290c0f72a89135606a8eb709024bc21ffd5f70ac90ed634c8912875f177411595bd07fe0ed21ced6312dfd0cd6010828c845f0044a1542058086023caf9413181aa11fc75b40d5845e121c11783af0262115c10281671d7614842928695090a11dc26183db073a03547158e331c6e18dcbf840d5873a08140b38521045e0ebc29284c307b611dc242813108ae3aec34a80d5128a3a7474b86bd0c6e0cd21cec22f090a04c422b8ebb0d2a38a44a28e74866b171c098822f08ae3aec34a88bb1172213c46383992a7e3a72117c65f040a059c29081310eba1d4c26a86d70a4a130c1ed8527073a569c70f822f02e23aec2b6892b007a0cd43ac95990f3d197e10281670a4204c43ae875309aa1b5c29284c307b60e7423985272b4e387c11781711d763a746f28e670ad61af4160874a8a4f08140b384d5073a569c098875d0ea61b5c1178ebb05ea1a5428686bd1c6e11cc4a28e9c89ab081470f822f02e2120c293832109aa197cacc8e9502623aec2b6892b128a2124a888e2c8cbf04c475d8de51bae15b44a246498cfe4982293c483045e04c475d8e5d040a387c0b884d50a4e38ac6f2856f0b2a56643f0881d1d19149e26a822f02623aec72e82051c3e05c42b6892b128a211c6eb926f2b325bfc71644d58ea607fc24189e2845f04c470f8ebb09aa39d4495884d118e21443f587c3108e00f42b68387040a059c06a85210a46149c1ce8e832b4e398c11788710c72540c0d689051152199c7148e810baa1bec01382470c19149e0988e1f1d76135473a856d0a4e2514714452788ea39fc07b84d5126a04c475d84d51cea24ac42887c3007a39cc0dc811e89ab08140b381310ea61484292875d0cbd081626a8e0b0eba082409884d51cba092c18e8ebb040a15bc2ca94db0fd203bc3e086491cda1cfc3258a2a89ab04c475d82050ade1384293870502221fbc245894509a91c1670f81311d76081438285270eba1d4c36b856f0a42148c4a28e9d0d7a143409c813f16d62f042728bc68e0b149c0988ebb040a15bc73a8e83007e599ca7b885085ff0b7417f45279cfa04c42428e1f1d7608142b789790fde536c3f487e701ee1f04463811b036e3b0c49e86bd085219a4383895e840b081409882090ea6148429281ff0eba149c71884570b0637940c4865f8746120cb284541b026237a293c20502623aec2b68541007a37ec6eb8e0b0a4e383471683dd07324c2c3df4527826237ec75d856d07b6149c1cc454182623aec2b68205242a213446387050a82375c7068e2d07ba1efc243865e8f7f38a40988ebb0ea614843ae85230dae38dc35e89391b12363c271923e8a8304c475d856d242a21443e18397040a138422b8dfb0f7e391472e848b0a82569c12e8de08f7f04c46fd84571d7615b490a88510f860e5c27087530a4214943ae824b0f7e1b5c24584c32b4e4bc470685411cc639a41ee879e8f7f04c46fd8ebb0ada485442887c3023606dc0dc87bf0a823994bc58df88f7f1d74104831d05c624ba382c1311d7615b490a884924da0e5c10280d507b61c1422b8dfb066a1efc2e386b1262604c46fd81b9035a148429184bb29161a144ef47bf87b604c475d856d040a1384a5095a70eb256643cf93091cc51e7e424926d108e49bc06a85c70d7a39c44df8ea88eb304c475d8de31be6378435e82c0866b04c46fd845709c2397472094a109761d2c19a8de28e970974722470587b604c475d856d242a149c088865f9c5204c475d856d242a212493688510f8603542e386bd1c6e11d451145279c520f6c424926d02623aec2b680d51c3e171c35e84871c6d081609882051bf6149c1d187051c5600cc32f47058262149c1d183db040a387c018865f0e0a0164a578dee8e0b38e472e805b295e3a7232fc1311d76197c29383db01aa2454af787052956214435e874a8cbf149c1d183db02623aec32f8e748a4f04c41028e1f1d7612142938e7507c6197eaf780332956214432f8e3a8a4f04c41028e1f0a420ebc29284c3027212146fd84870a4d1d2eae9865f8f46546a293c1311d76143435e8e9d1c6e123e1f193fc875f04c43a9875d090e1b5a102c1310ea61d740888205075e149c24784750dad149e0888205075e569c0988ebb07b60e8c2938e751cc615b4984452787460f6c0888205075e569c017807302623aec293879f0f461efc42889290a8303d408e4527805e) (ReplayFast.packedGroup 6 0x428c86b90d5212a0b0c85c436b85ea0dac16c4a5194a2159278ecc670a1a588c5b84f0d898611dc41e4f0589d232ba781c6eb08ad3bd63ab8738824b04d409280289de716ac7024d8b9e8a460c0b8905a93df0f84788454f8a9e27bc61384e51b153bbe50484d89dbb080405889ba9daf1bdc26f4ed5a2b20a4486c4ed380360f6238bc4e90e2d17062b685c09d9b00f47c846a98d5216d21e4c6a907913b1e8948ff10522429a762d0290522457a761d735052e1422758ceb1053a3ac414991389d373a6c78c4ebf85263bba74dce9b1e693a5674a8293053a44d24cbc99721113aee149829f1fbd3ade75b8f05052e3c2275bc293053a3caa758d76f21353ab616f8ec49d5344ec7de829505364272753d02721ba0a6c8e54ea39f6a0a747ff4ea19faa0a5c7f745c1a72a170274ed20523de0f74918416f805e05ba74dc28f1ea13a5e8ae828f23953a5684a829721713a3e8a090c3052647ba746cf3105263c42745c5ef050d3a1674282a1052e3f72742cfff053244d2741c4ab29dd0e161c483849d0317bc22b4e7f85363fea73ec29d053e3fba73ccfbb0532426a73bd02d21c60a448b04e7595065e8c3ac4e7385420a5c7ef4e719ce20a8414a912c9ce3463414c9126959f37d40b98299159d007e6fa8acf0542007a737d74b1cde0a64b374e6f9f560a4c7ea4e6d82b21aba734c49908dd27d632982f0846308c412289f49ccf0fcc2174e65842a2b42731c75d111539762f3844e9cb71a9c18d4e518eda3d34a4f4de78c8a379a726c57d1c411b1e3b586c69c971db43b28dc89c8f15dc2bd972921dd1c6e2bf871b0ec139162be979d2ee21c9c38e87609c8305c40904e3f8bfe522271ec7f909d2138c61b46ad8d5a27da37ac6f10dea173271dc12d005138e6af8882129a5387e3aa8e1e9c6f468c8b5919f23564694af888212b8d0d061a087c69c6754248c94e31a32a1af48f84e2d94ea585a715c6bd228938a682b91a31fe6467c12f91a49c4f415c8d191ab232a38967e28e23a64a541a710c7ed0c1916c62d886d70d460962709c5ef1c25387e2f986a69c3753a42454e198d7a427a70bc5852a2a183270ac60b0c121a9a709c343050d383e207844e9c1b02f46024e0b8e9e27da45dc7771175381e1d183f89c0b03541eb4c6b98d614322a1c54307a937ce3988df28e53129c1ec471f8e3e1ca26ffc56f29b137f692c8b0a9bf71a9c22b4df59bea3b741f190129bf313a4ada4df79f6a4ff48044df5a00e402c1f08eda9be707f410195aa9be3179437885649bdf4f6c35485649bdb2e64685c3211a1537a63b28a4487930f242da4de78c8e122a6f2c0192cf5378e72f8d3888d7283423547298e52115a6f0c50f0869377e2d583d49bbb37748358eff07be41c26eecddd07c60f7477a4ddd9de60f8483046ab9e86469c1f0919a8d4f1aac35385649bb7282426e4dd9851a375e2ad82d89bab4c64b194dd18ed61db46c64daf8bd215926cfc481085d31ae5cd8d3324b234f21a0c3410415307e38e872708ad128603684a0979752ec2614bc388fa10ca550caa11ffd2f0635e91bc972f46d48e483dd237d047eacf811e96cb59d48ad4acfa41647847af83dd1ed105ce89f8acf02e63cba567c3dd07be3cca564c49907a52a767a48a9d23912a868e391c320ba097c8e24a9f94021b5a53fc17d0306082a00fc01f14fe46ca54ec3e1237d2a6eb3f8ff285831af42b582c095331cdc3aa85b513792a5e5698b2716a225845ac4a95869e1bd41ff4a91a09605c48944a8f814615841424a8d8142031a545c5892b9d29ce53990009513193c18887ed0ac92a1e0b8948a87ff09e412383fe950b080c0fe81e095071d543a686d6950307540e6820a943b028c2f8828b143a106253fd1c107c63d1a53ed1bf1e920f7c8da4a7b9402148a53ccac906b62cda53bd6b513ad29d60bf8187041529ce35e900494e33eec35e8fbe94df280c1054a69820200a2533c50d2d862e0a532ca0909b5298650684d6945728aca744a5f806a1f043d49610847753cc11d4a5b945a0c742d285d294af1c34385923494ab15e42ca4a538c6e532a528d28b0831293e32782d494432884527901505224542527c293053e3f6a526c5ed0831292ea2f84329493176c8074a358e0e28d2523c5d9071615c431b927524b5097e07b81b7006a097c3dc811e947718dc7654a35836e00d4add4a2fa20a28ae9a892a2930f15c42ec838b098e18dc456854710c621ec4c34a2388261362510cfb121a20a6484949ef89d2138c60f41a1834a068401444a189424d524f1c1fd2735277e30b971093b7521c1f096648c0f0b141b186069397118cb6449c588c6270627d94a8937f15ecb33406b80d6019c10549a78ad654824bec05b07c224f24afc035036e22aa4a2c56b24bd24f60b8802f010924e62bb9316926b071c105492f9a920c845d649298dda0d9c39b4915936204f4af049138156082a45dc6a30dad223e36f8359111d22e610e819d06ca0772438c3671a2d20762ba823c81ab035452345ab81aa16aa2abc0d50aad194606a86508ff70354b5147ed81aa608a29ec0d50a791f1e06a96d48f7f0354c07479f81aa553a3b0c0d52f051d7606a96dc8c8f0354323464581aa19123acc0d52da51d4e06a923a8e970354bd2417b81aa05ea39fc0d52bf5193e06a864e8e0b)))) (q (q (ReplayFast.packedGroup 6 0x2fde0dc81bb1f352e4e38c87210ec114de29b808496c32c1c6fe8aa8910f2fdc5b08825180514ae10e8a06876b14345ff83b513962e4c4438881119e226c29594c319792e4ea589389172534c68c88dca9a27084c2994d099a122e544128d1697ff34d46898d3112c22ffa98cc21516cd2ace1e48dee95572aac9c48ab2a62b1db436153139e0613f44e7530b806600f477547f18fe25382984d54d2ac5077610181fd03b94bf683294bf20854bee5e784e916d522ce30b88b2a5e32facae652ed93961da43b78dcc9473037451c52e5a99214ea033c06708a13cd69128f7707c647a2792c4650cad36de91991f107c63dfa4bdc75112f5356e08287be939f1d3c4e74d519aa2356c34d8db68d530f2c3544f218ca23cd42248f2485874aa479094bf05854b5e90983e31ed94b0e1c3838d23d14afe4de8736a56f194ca3e431f93760c7a958c1b520614ab64bf85790ade47e2954d0b9297e46d21e4c7570791236646c95eaa543067c26c43b59a7a301451b8d451a3228cc1da5297885e110cc00488386f6220a869c32b06bd422e84595bd21a50b0e8a0916f23ca0b0c8f44841836a210294ac0391f694a363aa875b1bdd4a2e2d58564a41b0d541ad8d66a3c758fc90691e307c247e219ac5ef068e0cd43df528584063bca93fd81709bd3b5e0d48ed68cd3420c00d801d0cd1394e729956289930864264527d81a24cba93cc76d2c3e1db435f42238446466293ac0d5041609dc06e80288d4f1a9c9ba4127824e278a939c9b925d5244e0538912a4e30a4c827525fa0ba42e48da81212389496e06280c31371494e0be92518eba504a927c1010f3d492ec0b938ca48f1af42b5816e9da70f5c7698e04855309cc1544ed3803606aa20bc4171da5038600e80e102091a8634f86a0a36311fc0f251af80fe08649649632a35b46bc8d8870b23594906c0b842ea3c33b3c1508f009d6f2f5c1ac8c7a9d373adc74d416182c2478291fc4911e7527d64fa9146a29b176c8a6523b8952379ca1f520b85fa2dca904cb7b16fe2d7472f8b78a4071a4cadc51e181be5bba33bc6772b793a0674093f89dbb081c76e51d7878e105c4fc51c3b0b65004b5b51c1b07214ca8dec12b038e035401451b388ee11d417c81e6a33b084455b51978432084c5514bb7a5ae2dac5e78abb176e2f1a8c9c3551af5305e1ad8357182d46462738dbca2e7120423f82f89e0f00cc01f8f06a2d346549fe90aaa2c3465c9fe90aea2bb11fc39a5153a14a4ff48c151518cfe56a25dbd465176d0dae1b582f8a29f19c43408564a29b15d493f823ea28f0bc4a8f82f8a1df0074877465fa5ea197c145407d865201f41205133a99a44ca8a2c10505a944fe2508452a2775314a004e1386fe384c22b51398b4e3812872cc1f25cd425e84b8fb70532439289ac0cf259144cea5d83d12bc616bc18e46a18d420f5a896d4410991448e9808a42a243115c2d586aea1df006c0d5806a96c72d8c9988b5ea13f1a9c18c43099f7e0c2484f4ea18bd21ddc1c18fed311a1efa73fc6372e7d39c67388ea11ff5198e33190ef1cfe42ca18ac37f06fa384ca7e96c1248e115c18a83409cfb041416c466983560352331d0ef1cfa5ffa29dc6690a76198a29bc5370235447ebc99297295944762ff87671489245e27d89169c77050471d50fd8bfe085c3b684e9126e0d6cb43932311421af43a3961aa1f344ac8d48293215543de2738b48a1eb17fc31450f3817a4e0a878c109069d43be7f790a5053e463252fc9f10895210652f884106b943b614d9036a1c745cc8b783dd22f54286b8e91d69f83156c7e05083a1060f5a84ed1eb297e43627d3d0db204a0a7c9184ea797b6063c63e4ea39d4e3a8c14f82a121713aa67d38ea891b7224c46d4beb8c2e18545f55093a446456490882c322f1420e37c85aaa1030f1420685649c9708047255071941a136a0e9c1d30396082a70fc75b1c3d418616b96b50f3d416e01e931487930f244de504d885a1144c12504b8b0a1fb438c860ca02b15bc9e6823ea0274d44882410582120414105500f8ee21b5a7e9cfd32c0d3c0e3ba8f02a0175ad432241038206195a803d4bf21bd148e2918c1f04f1040e08189b49fdb1a8c3f64fdb807e3f6a7f3c771153d3f963b887369fbf471c81181b520ed3b3601c8ecc9fb700dc01d8f969faf19ec39d4fd58eb61d5c32b89f094bf06d452f4fd3a4ee56f27e1c6172e153f062a6860c9f7b11fc33a8fb1af8610ba54bcad3152e0d645934fa993e211427d2cbd318da0d6462e4e4b83f6077271ec5291c7909ae305826a899f13942674a0784f2281a6f9c3731be5269e01e89a6826300d40984a258aea28924d6c76b13590b3637882cc93971dac72546f38de6272a511c1a7144524a63ba89289ed70b6c19e854d0a965b7c1464f69811a02247b3c017005128661088a189ecb1474a124f618aee5fc23eac3790fa93d4e11697ac804b1da40124f4f853254ba7a6c76b2d9d3d1e1bc965e9e8b537cc0b869503aa10b2400c6391001396e27d84369043554c41097aa9c6b396c119831693ff0c5c18e82370d4d0d2eb5589fe859b0b341a541a58042069471a4f3585a252f41694f3397de036c6144f2f8c8e2982795cf7923d60f8c9154f299ef205c483b4def9bde115a793c41d0842122a4b0c35912c13c96b3182d09e43) (q (ReplayFast.packedGroup 6 0x22443178c730faa5bd4573462f841e3674a4b8c74878b066411d83c50b1210ac21197c71bee606a1e2c23b0b12005c3178df7162e106c2f3860d0eea1cdc4de83c509ed2c5e21783e9089518be11d82670b12066416183db0bea005c270841f084a091427b825b04d218bc1d683c70902143c1798a8b2d5e0af49ca844f1c1e07f407782c707061d8c6d58c0b200e02f484d8a73962e227c6898a7316a92c5e4428823155652c41858b16a13702f496c8b2912c22d6a803d0091fe6409476f95451f35302e9eb8fdd0ee614b470c889f18162a8a7eecc3f18762fbc718d33118253866b46889f18162da49f38b5e9817208c44294b10616302a6d5cc2f249e454c1ac94b92492529a539c35b0cba29cc6d580bd156d19761ad912f1e8244048c18fef0cba016405e95269b570c8453980bd16312ede3b985328ff34f5c5db90c1041e1fe46d587670d2e185c5a99517276d36ae6e3912d16ad2a663ba8a989b3b1a5cc208c4e985f2f6c5ee8fdd17a12f062728d9d308237024accaa516ee2df49898b7a8ff336ac6e698411b9508ee1d180170586066470c8fc105f20bc408083db0bea08ec215842325e60124a098477151a288c5e08e310b6e15f4bf6937f27962f647ca948b23721c2c60c83550ff230bc4ac8c3e9c6345a45ec8e311f2a1af48f693fd21b53e568f893fd21bd38c669893d697b347ac9fe90d897830b0c17c8199047611dc21594131446012454692f31c320f6c2fa8bc12fda4f2c927909d25522f647188bda97830f6c5e04e3186b22f6463e4bc19782493c84e92a9274a1c2c8038e3084770b0c70c823b1f2a426c2174e1985f20bc408086090c1645cc6e2d2e703f61dd4494897b139e4b5211dc2c304765fb42f391731ccd08ee2fa8bc11396066416182f905e204041ed8a9b1f2a42746e2826f1ed211dc049823a9b8b092c70c8dc4a5ab0b243df524f995231647ee8caca2a731f46258fdd18fd3e568b982c29bef25ecb574c6ba0aa06ec0dc8f9489ef099c27b423b9bee4aa48b4909d037608ec635427f812e538496a827ea25f3ff48c78295225d43066818afb171e33bc67f8215308131ae86190db21be1af49d74bc196fe329c5758cab18ae085434b423b806e08ea0ccc2c3094e5bec09f821d085210ac0f094a1033231ac9748fc0876b29cc7f742c389660e8c1da958f07b617d400b82c30c12182c9878481196225eca09877512521cdcaf2924f137a172c973820d03f638d45e08ff122c2454c0dd90c0978314345e08a672c9a1a5c633532f817a300a987d8450585342e6368bd309d2319a658c0132a7526eeb6b8456827b04f4095802885870ed416189bb17ff3964b5849bb876a0b0cac78481085e0f6c6fb909b17a642740dd932e85870ed49ed8049038e108c06181cf1f82563c1ed85f5002e11dc0958f69005226ec1619168937717a403597ed04dd0b0e28680171376589c1618bff0642342c10b8cb0937726ec12a95d7062e1d5498753dba7b60ed4217958f07b6605c17b909d1292262a9edc481076937165e88bdd2a3a2afa698cd3109d213946e253d7988230f456a93e717e54d565ef8c95194e2bac6559313842261021dac3a3076943c63b998409fbf0b5487882d298d7087497e492d8b1224b2559c60912f61dd455943b5876a129ca50931308aa14342fa8c6b16c21dac860821106a202cc9e28b83197a496465c435186a23f7a989d845043a3f0497ec1e10332067c23752e992f64c4c3ba93548c5f18bc1e181fd2fb50ed6288842b0bea0ed482b8ff3230a06d486043b5894e143c288847107694ade2f4930697ff2e6c5548b9917ef4f9c5c143b58a1a3f04bb8842b083e13841ed85f521822fdc2c492611a362a2c134825b0c1a5abc008801507f259fc1d683d9089e080c10393cb05ae2ffc18b80bd07692fde9af8df717ee46e685c93fd23692fde0da92fd06b62fda860cc03180a3f745f15055a0aa46240db8feea17b0404b1392b705a1426ec0b82f69c3306ec9544bc19c324ff4ba38bc1237138665388e19052a42f48604e199c32426a8cbc5e925d204ba19ac33508ad42560b88f489fbb185cae68773842e465a27bc26907f10bde84a8fdd05ed058e3b984f702c53fc67f893fd1f554f3610a87d49fbb0a6c1478fdca12b3ed484a829521714f0613082632cd94ebe7da90d700725cf24a2c6bd12894ea684296ff21994e968f694bf21b54a363a7928ca60b046c982853aa17b1af485e4d0d9be20d3a658ccb10d2e34329d0ce3123d93b7676e8316a737098ca5d539987f254041375395859a0b2c9bf4535889611343a88534a50b07f4942539387c248029c8c3c50c3e112a797c5551e5d4e36227844d0c3e0f5a32ac655021a4dfe51c937d93e2113a744c691029a3a2424b53738ade06dcb4c535fa6be00d401d8fb4a6bf410c01b8f9a97ef41f4821954120e90d465fb8350a6af07440e48582a6ab379c237534d9f8a5d6a956c0152cb925fe956897f219615ac863534997e2303c619969f185542ee8db891b21754ce62cc8998a66b11a47b45333947211420bcc693029605e2997d1b50f1a42e2707c0291472383a992c91b236946f6a75823c87270e4c2914f3987ba3ce28c8d06520f20f8c77c4f65831e3d926fec4a5287d14d60fe85349a6b073c8de4bff96162c4456189611601) (ReplayFast.packedGroup 6 0x1da428c9635113e226c45088e9119e1fc45ea837906421a4cb3286c31b56530c5e847f1a60e2f6c5ee8abf2c6a228492a889b253e085c17d8bd125fa185c95c863d019e602c03c95630fe203a23d2c769042e14cc44f8885296223a43e29259261e4eb4adb87a5258201e42b5953301ee5bda992c8a103e24d025ebcbd7264e2f7a5ebd30717b6085c55f8bdd09725e3c5eb88a100fe4c92993c6fb260e2f6c10b96351136228494f925517ba2f4455f980b25721a5c06792fd0b7a5fccc2d80792fdd047e31c80f5023d4c9692a92fca62711fc47b530f829a5162983c4b317ae4c1c25a8bdea60f2f4455f8bdd11ab033c30b88d4a5fb49345e852f1897a2d72974d2e929854bb6c2d925511425a32974c569042e14641bd80cf0c7a4ae4c2d80eb00b216642ed802d012e01fc2e388b524de1dec7a9945b029e1f6296fcb5d157e08645e886172e2e12ec5eb52d5890a10ba4c3c599130d26eea2b89baa577176c1404ecd9fb63b328dec57923794aa6b418b7a804749bc0114ef58ea23bd2953d4d51aa526264c4935106e9216e1bb80cf10b5495e92b80e6a4fb15f453d979c8f3700c43cd4647966a02f4612446f8c8e37bc237524f8a1e24a2033d50100ce096229bc02f0a6d043e101810e904b2d745ed8bd5104a2f7a63cc9a918f1492619a9820a3271db48c952378902121421a520d8bde0a228fcd24325be1f1a8cecf3b22f60f8c8b751938ede32aa8aec7492c89454e0519360a2635dc4ae78d0c895b0f5425683d8a25f30bc219512d9efe48cc1f0920690870f8480843e58b7e5c5442183e48d2b392c3e38e4b0d2944862cc8252a20f0a7c88c50fd8b560f5a878d81708a51b1e77e86c6a183185c95d509d9ab60bd284dd3252171423eb4082f89c8f391c953487f90fe2152825c67b0c163eb2803c4232d76113a7eed1b523923d2488398652309343613c8d0c8a4718842914f0985423c223a9d1991e3e1d4a0b7c57102dd3eb613c89bd1fc9376665285bf194d0d160558105068a37625e9c2f706a22f4a7b2d28d09453d163a7875522ba4f7a166d237059a47e42b891f6859b15a42b591fa81ff03fc1664f338cf228c275dc601108d3ade3388fa89d0b3a149068c2706ae3042742ceb71919288670d82f2856b0ad47d683df14411e262bb87889cf31d543a6904a9c3304cc70c847d2bc1393e25595869c3312140c44d53a6ca09ba606cd59181a139c6a94dd7867a375cb4842cd859a1592707c2a11f7537c68478e791d76423a6e2c1b709e110fea48843e9b5f36d47278dac9b57188cb304d998f8a22149b795d5296135a634996ec821f081c0878a389a63083c8ce4c3985263f8a617d8171fb1305e2d783d897d7305c8c98c4497831da42994b43852644c259dce852e352ace10a888295572f6c654835918f90c068e3922f245a45e418091589533138c6e04a978fda4a2a54acc5917a2312c4b08c5295134bf42454a73817a3112102c6472241040e0478205020529a628c851d0a3e366250cc52504b10e8606883a08e1f1d9438748e78ece239a180c29706012856061947294230d949e946a98c3e1aa24edc52925d925661b39564928317ac983490b846e29a2448c2351b5d1d163a28940860f0ddc18347f9a8da3d123e9c211264d1ca628d8a14877b0e241de472386f6286238dc5a72e911b66391871a8cbb1db44ed462f846e2a222e0c5851421164625d8198899f184430988a8887f32a464e84e717b50cd6b6b833487930a54a7043c7825e24a4ae7423b8476383a1e2cd31187a31142718c38858737c4a3e41998966066211dc3c72665066611d85890c5e37dc1e28199058617d421f865d0c12005c3ba8737137a164436c89cf1e0624a411c83db04b609a49738a99079208340fd83ad07d20b2439485c1099e1f4c05987f90ed6224457b8b3b16322c945a2837b0c2e036c7b24891adea4f149db861519d51fe667e8d711b760d5415447d3885e2a6c1fd80bd15ee2cecbbe8b24899f1db4689889d1142201492a84cf01660aac1aa87d30d2e610466747d3964e50046b444cf8eda344c44f8885085e2a6c1fd80bd099e2aaca588b428b8343042e08b531b8e4e9c6b945c197821a5c8f585c124551ca69eb8dab0e5230a461d8bef272e1dac9e847298eda2edc9788a95113e5d0c5b4443f847616243178df7078a066416185f5002e4d5412d82690cba4b9c6178a99156618243ba89cf12521cdc781820d03f625641f4831d22a61b644488c7106ee063c21f83fb085e02cc72c8dc505e604443948c5311062b9a394c76d1b3a57d4485443f8e52314c5738ca51922185c067843e8e531db46ce84cf193d197611d85890c1a179c1e281992ee218bc1d1842f09ee0364394462f8a1e10ac21283c50476099c0cc82c30bea2a2cbb884e107b6096c13484f7075a18bc3fc8a9b13961f4c05e8a730cba2bdc5aa8b2526622d4232ec77317d619744b08a9721fa2ab25f5cb4130822d62539c3db0c0e621415e84a714e51f4e1d684e11b561f4c7ee877317d6310c615927d17e12fae5f595ca952b2fb434b8c328fa70eb454a8607310a560c0c582bd1122129c3e94dab95a22b4c8788aca8fa738645b38f33279a3032317d355185e493c4e58959041e18bc6d59153057a1f4c605c11105e518be1078a950c0e6214ac1818b057a))) (q (ReplayFast.packedGroup 6 0x15241bf81db13fa1bbc8414a4b978610c238fd2e7308a1c7c5254a698c3e112c22781fd0b5e154c2a490e50c19293658180bd17f5049617c8125289d26c6542842b03b921162888a848ddf102c9d9842d08661bbc02681a326fd210e2c2860c9013086c70c46a59dbe210c81246679d8a437a283c1e517a511ae352846a8603141c26142ff8642480a0e2c20303fa077a0afcc1f06e9050e7e8862f297501ae24088f700d6504c0c18487090a1204052842d0cce0d4c18081c5002e11dc17f80491cb2050c0ec815f05e22f74891466780d6060c24281c5009239640a181d90ccd0bfe305809f200e0bfc880466786de426a0afc06b090a1204a0980a5085a07140af80491cb2060c0a1848709860dbc0cc41c5890223dc0af806b090a1204a0980a5085a17d40248e590306050c23b8a23090e076400b80b30222199c2db8e4d237e08ec1ed84a703320d4c1b18a6917b2071465183c5139618a446988a3176e21144048d9b15a1199e03594130306199c2539617090a12040af8477144607649a0854f19460f14b3585bf11b3246c8f6466782be01ac24284812826060c23b8a23090e199c2614845983236fc5aa83911a01199e1ed81d90ccd202665184e91b360d22333d16917b23e541e286bd2742246c86d415f80d612142409413014a10b40c184771446027c06c81d9097212d42549617271a0f4c0af91bf072756942a7934082bf005c03584850902504c052842d0aa2060c0248e5902865d94305848706de12e400b8f3480d7121c2408477002e01240e381d7039e04cc0618d35027a01ac71b815f2ec65aec4e786090c160c0418f84c3108a2f841c9431f93623d920afce37039e071c00b80c3009234d424081d727d2199c099813f090e121423b81d902be108c9508301237e5694b719340860312e40cc415f9c6e073c0e38017018604f403580491a6a12040eb93e90cce04cc09f8487090a11dc0ec80b3085a0c041ed84b907f2057c50e831f149a1064a3e855b1d4a254c404431f802e236426d8755063e202696991b882bf073c0e38017018604f40358667027e075c02488090476057cb5490bd0b9e3f52180c1d70a0a1214240842d1c6e073c0e38017018604f403580491a6a075c9f48667026604fc243847703b2130c78681611362287425190bd0eaa0c045ea95eb2dc63a3c74d83df229538de24088f69b37366c47382112631366e614911d1b3507163f89209038a083c6548ca7193a2b9c64c8c91194a31f475389cb0dba03440a686910c2a0ddc94e4ca39c7a5d620e2c9db038a524c651434989d243da0ecc0170092566c0ec82e705c23aecb5f8a8d282603641a480a5030611dc24084851dde38dc25c84b50952585c1348a831c721ddc87e4e39814a10b42c48f3515063f94ad28e850a9e472471c91ce9e6b1b542e492bf237d38de0ec82e7257a38da71cd1b723aa462431b8f609c6f461c75d9413014a01240c18477090212140ec82e105ce566c89380a501b2005c7778a8d2d7e0d24261848d04b65afc1348fdd1c6e3cec71c832d22b643ec8af8509058138e68bc8db71c723cd279dcf3b22f645bc1f1916aa2f333346b08c7b1ac64f9c58f516ba2fe45ec8bc86bd133938de8958e37065a45aa8c3cebb0092060c2409413014a03640ec82e72b3602440cc96bca24f066421651019faa5ed27a0c0d127f53aee09f81d983b24f3c2a580fc83b346b4133813308ee46b40eb825b2b36538c0ec873b279e153413497a701664af428293d90e9e1d34a3e95eb1d4a0c649699345230e463c8c59183231a449c7a09101071a18dcaf785991d754d16b27964d14ce14346f6950b27ce262a969c73b25a61b8cb27964d14ce14346f6950b0e1a0ab2969cd4118da330c58893e71a8946b672c818325a51b8e8d6918f23121c1c8c642bf8dc60afca0746a784ae1a9a5c9c585172546fe2be97711b56174a726c7510eb639328a5d1bf22960a3c8664941889625042264dab8daa1b3472641a9af4e09ba0d3c1a9034e36aa9a0d22b1ef2436424791eaa667131c4105327a30a472435e91cc8fe7421485190cd1e221fcc86f4c6386a21fc21c2c50d18ce0e14631530f83424b8284ec7772cf622ec84e471784261c5a983c8c929ad4bf630b85ff30ad4bc613390d680df01bc9b252e98afe54aa96fc1b50fe14b06385853aa56b15e40188240a4a706b4a2f43ed80ca0fb404841838306494a931c88903ee55bc24a52598d46403a89fc1b702353cb604b92630f4e2304ab380c106b25fca056c0ad1c5937be6f790fc9e3b4d1495c4dab8052095416c4bdf8e9e61823cdc0590f351cce3998bdf0dd22f8637385cc97bf2a0c3994bdda26620f25edc03729ea57222ebc57929d609021c2cc690d622dc4623861706f60534348848d042e1db429485192c6a3c74603889b11424a7c4579255119e2b6c31f861706f6085ca6180cf30164ae4075985b0576175c95a8569012e01e407c838497af081c89f4bd58a1a2dc46348c5f188e235456d4bd186c606aa5aec2f506e92afe30a861719dd2a466e59429187925d65488f2c92e3079ca5494508fe31fc45ae84b717b62f744b88bdf0fe24b7a4b8d2f10fe34c1c5ed821717ba2afcb3888a1119e495444d929f114e1fc45eb8be10ed225d44b88bd10c2e4ba4c0547f1a60e2f6c5ee8bd717c2) (q (ReplayFast.packedGroup 6 0x4a0c36f88a311650f762bf86450ac9047e6468aed00fe2e02056c3dd015a0fbc08f857f0b4e54aa200c1711d910f7675c8401023e38bc1ee8e1d12f21f8443a845d0a311006204811f09f2012c200803304b6566c1248eb91cf638747218e6b07c605c402c82fd1ca60212200c2671bd502b60568e9e87832e4c38c84d48777275c2bf979d080215921dcc36f0ff9099604f80a11c5902b608f851908063a4c056845d0a3502b643b84d107720eec1e0811f015a3ae413284871c2102b605683dd1ba50ee643b84d1015a37ac1dc887709a20f0472182651d7114762c287210c124a2a27cc4f90a370f7470e44f9823e13e428cc4751d5d13e608f847f08ba21e44498e030a361464bd98eb489db34ac2af80192ff5087e27c819f043e077a22dc2e92f4d102608f84831d25100e241811e87bb121c08f43b987ba0ee482344018bca13520e7c06100be073a08fc401023e380c20184271d25100e200811f1c06100c75e8ec10a3611c4757845b2b5e108475544019d82100c75e811f1c063ad42008e932f7222544268f8288033ad42018ebd1d82047c701841d08023aaa08fcec108063af42768eaf0a3a3ad4383887b1d263f142048eab0e0e14646e28895118623e472b80af0be2225c46f81b7006a15c4482811f0a8a39ac36495751d0d147676084031d7a480c276c4ed1d26548c43244ed80725eda1e0c51f0a3a0f02204c0990a3e146cbd88e6c8807100c27684090aee3b02736c51b0a325eca2bbce031d563a4c2bb8e6c880713b42048ec11c063aac201886588fa3ad2201c51b0a32219420144ed88123b0470184ed08363a4a276d1d31d7213b4825520388e23aba276c0390a361464be6887b10a2213438587eb112a3a1c27681b71c3a56344528e2ea3a7179cbf686fb10f6412e20f8eb490f7146c28c97512f992196432887b112a116c2768eaf036e3f1623d8e1c9cdb61c420141f38aee1e440f99286877349dc1dc4409a8da3b042118e6d1cae3aac20486b3108e3e0e4df8fc51c5e076470e4e6d88523a4a1ddc3dd077102b628f851d00b60f7c1dd40a9815202b2709c2871c261f1c2a9855b02ae39b27a5c5512d6525ce38389729df73dbc7c28f831df63b848258f4aa3a33a8caf282f6a36f06741b281e094df005c045808714dd46b627088f6a32f085405e818f06aa039c0b881bc9f4717bc2ab4de581ee3e8a53dcde514f5463e2ff95d0a31715d49ae823ea30f4f7c2da8738a2f3198c5ee87f0a15f15e408f50ada15242b426390ae9a67224c3de4a059a7a34e46998c05197e2c346a28b9b029a0dec502516b81b20962605c2bd0cb2302a8b3c4e904264a0c94d98109907320cbae8c4ca2bb322c6128d651b262cd49d38ce4a0c34184070c02101c1452e5818d2517f6343c9d38cb4a27f322405e8c2282bf15440af5127965a2c7cbbe8af498372fa4608977d1835448e10a93b08d075c5c2df915c8ce719cc341856494df086c537499f842a267a880c585226143de840937c871f06b41c746cf8436281a364c2a125650d8601d8360803315f436786c90b921fb400c8e2088b30f6c22c4941b02e2502826d39d01d140ee8269167052a40ea872c087031142f64eb967a91670dec45950b7810e022c0d0509b8d7a41f2848c171227d420e3499314a0bf021c0458028a0b315b4a04411781ea045a819c6bd2ac13e8e0b892f696872d0cb9741bba066417c7d181bb20fd41561c680f72c31413614b82a11fc5412e15085d901324acc9ee97f4a067412c0dc81b52065412e80181b723a5401e80381b9036e4002803d2b123a121fe07b887e9faf00d4017803d1db53ef6c0688ef2cc93e5680481b523693d860dc81b52069253e3848571129d35be03889f88f131e243c8469583ea206434a4a49865a292234ac6391add07760ee869496873d8414e8b429ec3424414b90b69e77143c71c4e979d2e437278cd07b24e2410a437d39710de52c2786c131208600bc7884e13ad82384a784ced11e123c62777c18b25c12f5ec0b87c71d165b045eb84569dab09cc8b24ecd8b0e106c2398a609d8b185c15d4ebba0963f5a750c5ff1ae93a3e358853a8e7315944de87ed0e7138f616f843c976f1cb45db45eb84f24c3a2b1c5eb2ea911ae2b1846a9a7f483469f43ed808e0fb25ebc75b17ad38e61b392909a630e5c7664935842634c20e7c1cf126938de2f28ea09c33080c8264de989063ef2183c331060d373e1cb934c9b073a2c93f47298ed21ca232ac2370ca911ae2aa846a8927067c27f8017276a4ecc20584f51b2a1d5c95081a31b1a1da422a84631b362ccc6c1845304320eb46e7821b09262eba6e7c01727561c1406184771b9d366e0fe93ab147119f6266867d293534d648982889a434c94a414c6b9a4e2c0c5fd8c5f1bd23482526ca4d18bd26462e7899098331dac3b38d9693df436c4f790cc97c35e5cba94bdd98d641547fb81b520b12f4e660826e97a34a3450084c2976f192c8cb4a6988fa23da525c76725f918862f186208e3f0db45e845599daa408a098c03100763be2079c0f32a9204c21e7c02b018e48e20edc1db21b615b486141db8ade15ec8f641238c3e113c06e844b079e4e442ac8a6914965bc4a2f81230a22076c54246efa98a616a0edc61f089e0374a2f81fd089616bc38f861f08960f2c1e793910ab2) (ReplayFast.packedGroup 6 0x10b28e9c44f0eae4daa8c7c889015929761b192bc8993132494181ef14ba22728b5c0bd26864cb4a004a298a1e28a28a4c6eb09fa290a893c769293d43b61ad821309d217fc8c78747304d23b69a588eca1d75b3417950a180b652ba837c9bb24913e0e45d908e9ea30d440f282f70fe13c267c1906e9d2f028cb6d4e439c863c2414f829b1ea13a5674a8e969d3315e42ba9234839f5f7c28641c78082371474c81cf038d03febb895cf01fd0a1e2f4960d050d40568868fdbadfe476a15bc617056d3ebe06781bfb0165e3c2db889b253e06fc13749278c2e1eb43da929f11a63b14316824b124d31e65768b81191a32b463c8cae9e5f3cbc01f803720113cbe94a90c29d033cbc93d8f2f1d023c42797ce81006200dc76f4eb78ee2154422b4e8189724d7c24397bd00ca017c2288e2f84da59ea715c0df088a048c1eb4e0f9fb63ebc01a903e9bc3165c82c41c1a53e20cc0e046d18d961b4471044af87aa12bc1ec46a38d460d2a44cc01b0022226232dc65b1151365e423839e9a13031402944d58cf2143c26a46f58daa1bd43668e809907605498e490b890a4174239847d0906242a547cca30a9e16fc1e2490b84ce38ba0e3d2f30146071c4858a8e9837165c80a4a7d881a297a529ca5314a9002e40c926f05fa4aac005912094ef428453b90ed21d529de14e8e0e94b7378428648879b2e363c612938f1b2520960d1986a8c8b1af4b3446218b4e474a2d6c6bd03e5122698495ee88bb169c2e943dd8f1e204c15c43c19c564522135c72d0c16005c97381fd1d6d08ce1358233127e1dd400b85d10b9629dc0cc860907b909ae11992e703fa24fc3ba80170ba2172c0cc826b0bc6453a135c44f0bce0f72119c23325ce07f400b850f04d600645c9426b802e25ec22e8450846715f413192e703f6296c49f826d308a1dd400b82690a1e29dc1e083c712521cdc304845d0dce27d42e68bd522960bdc2148a7d2caa0a3cb16415f82be16b4310415f8c16495c131825b04961dd4244815f0a1e1024119893f257a61143ba89290e6e27d42868bd5110e34241aa932684671914135415f8912495ca80984504c6098411987750e5a0dbc1b387310e3a0df42928a1921de03640af9845049608cc3ba86090aca3cbc1fd841b2b4a45746418a9b224e02f460d4489a4ae5404c22826304c208cc3ba848906ce1cc438e837d0a4a286487786090aca3cbc20d83f88913495cc22826304c2096c3ba92bd127e4b9c0fc850f0972540412581990e3219142928a19112245ac686801b23a220941fc848906a1495e12b9256a4c724fc26152578c4208cc92b860b1379495e11987751c2a115a743c7191d0d48e6b1685d72de54836a8083f886230c4450c4ebb80721e225ebc5c91d7523963ba836717ad1b6e3d9978e881319e4204468d85ea143232dc68d0db6196c3b2851f11c9480eb2b9168a3a70fbcb1d41c98392074410551b7807e4c2a8a6c03d007658aa89ac19110c9412e10b876d0a66227c44294b10f8a1a449b783e12c891cfe6238c6715b6602c63446f98df21cfa7fecb7d154a2dbcc058b7a9feb57849754ee18a7a1d82768c77113190cd648983349d9f3b447708ee91c3a3b3a7e4cff71fea3ff470e8faa9f8b3de49c9922a9f7b41dc8d292231ef248ac923922e9f63131c8394f8387c241e276cc29322993b2e4ed85329adf096c6b74ec985ba589a760d7711f823ec270fce1f06313afe2b8853b0cca1c1c31b92229d7b472c38391c69d7311cc7ea4eb58b025b849b685d29d5f00bc17e817101ea3aba37ac6f50a793abe08e87b9979e1ee2755c33d05093a7e2399228979f49bc40c954b28b52ea65e78b8f26622ea2749c3752c7a1bdca179380934b26944cb46c3902e1b0a743c72108ad1a9e00b85490aa61a9a73dc21d236d39b61f792e89cd748b4384922e9a8f005c26a41c1831e09cc0e047d79a8e1f5a0bdd0f50fe1010e02192811116589404f817a94f7182c3048a7a9caf495cb464e5380d6122a721cee71da20a7476c45278af2295412080311d7e3c02268d61709a2513c02f852688072bac56e840315cd3906018972c9c5f471c8e691c52172387601d8e1c926721f4765434992660d245a784e516a9387652a87e90f821f8443a954110aa139c4554e11ac2e0104b788899ac4a22642c14e0394061fea6f5c41114c1378656d8c67188e086489a968c9ba75b043cf802105093716051945e94eb29fc53a80528e5f1cbc3968483086e0d9c32582df308a396416b4ab3a44e43748d4907b23de39047be4a6facf25364bad499f97aa32d46918b0327ce3492459d2ef21d22a1453740ad815a22ca4b6c0ad133d241e0568fbc920702b493148c3815a2aca42dc0ad10b5220e0568882860f02b418348af815a4a7244ac0ad27d51c8e05687228fab02b43ea487b815a3f2243bc0ad30192196056896c8fb702b4a6047d9815a51823ebc0ad0fad1e3e05687da83ef02b40fb4733815a1e3a364c0ad0fb11b0e05689068aef02b4481451f815a22ba28dc3a31bc11466874831a86e70dcc4f944f98436077caf0820314de3c7a26ac7710e651346030944e88bb18242d3927c88132a0c7f244038eda2a9410b95b1015a1a4c190814b0eda085c3e2882311d205dc18586c315b6044415e865905e60dbc1b6836315da1fc456f8ae915b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b48188fcd13aa0bf440c882111ae131c15942c983363fac15882e9207218e407a8ff9005e05c423e8473206240b408e887f0f82131c46f82b3a03a241420d90368563066c088848305e5066e23e82db05c640e41338ee504b63f3402c822b1ff205c401790012062401c385811b0f7a1eec3e088930f02237c23995430a7640b435d84f120aa032c37740ed859232b46a18ca506361db45028c9b0d2203b45be821713c2066c270851109f64de43f88c9f113e226c36e81910cfa1f14442882311d2223463494b126c60ac463a860718fe223c4b087db0b36291a158c1910dba1db4348821706f23d1c186865d0e5210ec1598676833731a46a1831b0d6203b45028c9b16fa329415884c307460b24656876d042e066c63a861d09d237e42d994971dfa044463f82bd0cb20d8c179461d9a860c6c35880ed140a329415884c3059232b43708ae88b670b246568d43194a063c1ac896126ce16ca0cdc60718fe0b24656831b1a8632940768b7d002e27944f0819b0fe21a6449b42b1859232b46a18ca506361db45028c9b0d2203b45be814d002e0c846348c750c0e31fc62a837703361fc449b84e9031e226c43088330fb60ac49de419b906e5e441b6813b0336382a164c31b01da2df400b850f0c3a0c846348c7506de290cbb08e1525ce1ba430581fb0591187630e8c9f063603b45be8d43194a281464d87a50b6e28fc8258c88947f0e8c3b682171b32227ca9c98450fe11e966a18ca50636281464d80ed16fa085cadb461da29231a218dc31b195a32ac634836f0767143c799823308110c6e655831b0fe203b45be8d43194a085c3b4928309d2226c44e88330f9a23741d983590dbe529c447896130224ef487f86390cca55448aa43b3940a326c941889f110a1da463f8c6906c6181c63a8ae906f2190422a8a05193603b45be814d18aa033cb638c9f2496560a18dd79518d1054673d806b142103b625b861d18d24b8c656822101da28fc5748ca504325a3444d88a1106649543d283830e9e054463a81573032181c18d807318fe0af494a80ea82a331a45748ca525c632b45028c9b0f4a28fc076905d2d1a228492a889f110a226c10c89e513c20de40a89389097632241d98c55019e616c39980eb005a02523d2cc6906da1e943f84741a1ee3ea2076c353044231a41c187510e9a4b8c6568ca5140a326cbef9193147e2ba410c801713ca278425d8c89293e227c450888524aa299c34c8c7f0c0e31d43a0938919260eb40768201040e43c41a74a6795d232941a997df195631a451f87f114ce5bf497780b300e6395a533c5110fe128fe09c8c68940b28142558b7c940b129c57484a5194a12a48c98217191201fca4f88a124aa03ac0678c5482f30c840bc47a593ca2784634983f06c631fa370cb7d0f4a58a230ec4bd195503b60c48073216e03ac064820a811f299c6f6964f27ce5932013c5350bce0e8c00b97ed0c1a0fe42c496010816107c0448f690c3a03b425c83f9011e0664819812b07b62f6447b8ca3069249ec370802712fd18761d185350bce5fb41fc808d0112023c20f840b084618342c483db002e187422881fd147e23dc25c94a1094e4a8c17a8a05070a2f645aec6e1004e0d244bfd3e7198518761d185350bce5fb41fc96011ed20234044841f084618342c48941002e37dc223837d147e27ecb838b5c8a6b0e8c1ed84390bea112c3ad87510c3a37dc6f997ed25a659ec1fc808f0a6a10ac2408d3104c225fc8b48e6321860e7c42388490bba49b48458ed10b5a421a731d3fd1e6914d6225875b089a081c0fe94110a6a10bc73184a7085e02cc1ed94a125460c6c17a91692c9e299cb2682ad1bd937ce2258df7089a037410381fd04060e8c3988535094e37cc25d84b90e6242f4731842ea17b1cc499b875b09164a8c18d90bc9be71cc46f997c7085d42f6398975707b661148b490bd0b6e0fe4a2f842ea17b593c533964d301637b66f6850c9bef005c6fb90bd0b2137de2a68fc10a1e37da969c5891c414ac63578e20a5572ae455e8aa5155a292c553529d83221c8a3ebc1910fad4a560f794a4929308740cf894900d60782948c4fb2fc14a2e31e940d05714a1e274983f017a60424ebc9d70a7949460fc820124a23c7a70dc2df1c35380e00b8e02a4ff537c74a527d826613e20f5c8890f6a12540f881eb01d1105e2a984169d7b3af48e64efda90a3bf49bc5277a88e4dd22bbc8dd0aed49c67dc90351f3e294c81551df81de4ab40b394daa123237c3e09090a21f48d4124917ca2170a8496f485d80fe448c42e83e6a19f421486d90a30582437a819c26d05ce0bac0448017027e12e471d8477090212cc03583db219e288c1b78bd91e5e0f148199270a1cb1af486f50cf87b645a2819d3fd23da47c432291da9e6b09043f087e90fc6177493b926d1e6a56f44a291de9e6b443c322910a9da356f44a290ce9d5b05548724e0f8ad640ca698cd311c1d39b633c8ed09c831cbc756446b8b4e39b201fc03f1c810d161018344846f153423540f38afa3cd204ac09501e5069e11b81a69e5b0a5c7964e378bc638da161c27905850d160fc8344a4f70dd4a54843ea4ef213c1cf91f0a4e3437c35e90da910f221c59a5257a5f62f1a090d1eb21b2488c0909076a493278c26149178816068c23389f126fe245c1d58a0d2ee2) (ReplayFast.packedGroup 6 0x5a9c23584508243048436cd2e90b4a11ac369847f0afe5a9c00c8743139637443b5876d0db238e47818b511ae236ec49f819709862f14a46896d1aa90486090847f090600642164121a5d2169423a846b0da6121c00b857f02425a9cc0a8fa92faa09b49244121a5d2169423a846b0da6121c2d4847f0afe5a9cbfd8483003219642db843704d209b40528ab308322f3c3538b150d261afc474889f02411a9e3539696979f595c5e74121864204847818c9b0e1a318c7208c74993736a46d2978f16812c5658a92ed1a99324e30a929926d1320e8a6903e943b10b421b8941143931fe23f8019267d31d661c891b2c5a3032634c7990f0249bc3f190152ab24ea2631d05d212a497a62acf5702e2419238ac43904c62f3c61c8715240a43747e991188e2b15cc9fe87149873008c8f74c0da7fa437478890430ae65c9c0b889e8979f46548cd90ab1fa6440a5e0c617172f1dac3164b93a7fa2df678890cd1c92410a5b2d1ef27fa437238acf11219a421438a90a280473d5c861910d22de00c417e802320292ba600e8ed294f7417c0c44a6f843258cc9928dd494cf02cc9c243b98dd60ee252dc2172e49293e86d9233244a38749154a47842e1ca2367c1330d9d290e06c8dde947f11cc86b45c5a1b617148664a1183420d3a503c59920b1281670e902093cb31346438b7515c23234067821725922f024f0d0d5208626fe12f90d6926f079463148d980ca43f2339c67f05f1117649a87731cc90fae2c083eb08b9086e099821b1d5a28f40458a0689db13b481d90048cdf44746de44eda07644f21ddc1871226417a18cc3191e723cfa18cc3df07c645d200cc8d90032172c18c80170c1219ca18cc019002e11fc2bf85cb09da108c2e8847514c212cc46c84bb01660eec1ed85f50cb216dc18c826917b245a4651843f29160d241e28321042a272cbc68629278a303446986070fa21ed45f7919719a50c6600c848708d60c6423f88d902762114874826307ee005c0388a03106d0c6600c84ed08460eec00b847f0b9617441ed88d90bea15fc32c82df0e5a0ba425d8475096629842db826306da2f648b4948b19460d241e283212f1a18a44e58c0d119a0c64474868b0d7d13b646c847f0776005c3428ec087770e8c00cc8d9003213b4bb8979d0cde0eea276c4ed04f1236646c80190da6320a00ccb930e5a09e400c48d98ba239841198e1690430bf45e792648ff30bf412987a5a4d60c9a3acc21125064a6c943471b87464a42264c4e909911b862888a108d471a7432b4699991a4f9c673467d81d649543c746658a96156c2f38a5e8cbb18543b7944a8b375a6c25295a50b361ac432e816704ce59e40ed8f2f00f919761ed95a5255a166c3bb86b12d36129432e826704c259e40ed8f2f04821f9c416832505f6199417e90e32dca59ec5274665a22e4434a8991108cbb166c1ed95a5255a1ac4b4d84a504ce59e40ed8f2f04821fa43f3884f118e20b419282fb0cba19fc3bb86d70d3a423a32ec6b108ee19fcac486650c6e26fc8f4459b894a5694133967903b63cbc2cd8477090e562412087e90fce213c46389bf27421806afc91e88b3756941308267094a0f6c33e96170c02166c3428bd50cba0d9c39682851fb11976751946b05ed166ead2826704c219f430081db2cf25d6c2ca87e9109e166c286836f05f118061ed95a5255a59e4b4d86992b121974ac4969b03b659e4bad85950fce20b446387e10a1a0c9434695f905f20bec6eb8363211e2d94a7486311f824b0c9128e9d2c0a180234cc4a5002e11fc351467dad36569413381db2cf25d6c2ca87e9109e1294797801702ce01f433e869925c6166c351cec1086d1a6647b95a5030e05fc252801700e6296c34c859b1d82545469a8fd88d3356940c3817f2cf2129449f83670f8e2d947ec82911cc22a6a33ed5a504ce5a6c0ed84a51e5e59e40b3807d08fe562432ec6bd11b116ce2c58e40894b0f6cad282650082031c2d984a51c22141230ec1e723d116ce2d984a582ce0f6cad284d104ca010406381ad002e099c04384a48b6756941ed80410122017c13280c700c22a047088b9704ce59e413084d100e61fe410e8383257a39ec5b2874f09860a3c1a584a314b611d451044a5805203bc25244d1830a13422d7d8032aaa52dc835459bab12373c9d044a583b629ba21dd16f27fa428a1f6cb67174a0d645e4437981da2b6c63393b918c10c2618492348637063c36f88ae86130c2414f8c3885a74ab4a279357136909763bb97a2845f15d4ba24163a28e0b4a028c279257d013ec2287710e3a16ac398804f095201449b283d729de00445e983d70a7a110c06c842e80a31dc425493650e3a16ac1eb801b00221a8c00b804f0b0e29ec75b8eb92db20df489c404f809e1dc438d8e74809f0c6c027825d094a561a027c31b0a1e08bc1ea95db0b5e307c12e816307aa155415994cd04de2f4c00a804f00a237f2117c2b3299a0ac20e4c1c9045d0c6e72782b3299a12ac15883d284bb130c159850f308a097424c94cd0636106c245822f2b1e513c137431b84ba533416483ed07562f4a164ce53085d0ace2d3979c84bb1c8438c8759093a0972158c01117a5097639086810ce21cb438c8279152d066e2c6805124c2066c2428fa08337066c7f58ff905620ba481c863905923b94239847d04ba)) (q (ReplayFast.packedGroup 6 0x164cbe3914101260a5c29b870906b247c496682490ffe08248b74537a36a0a0c804804b035a164c8a0829704d247b42b4919514925fcc8b788c5049220c49d08328862f0a0c80491b5062e06e421591ea862f0a0c804825b221a162421194e3232a05c4134802f00960c5c1e4c24922de03d417e87b9022d0c5e02c919502e247b4017811123e24e84179856b248e24348f491db0caa1264238853714560f6c899428384d20c5c8f78589232a47b414191f127420f24832946f04b645bc886800b05fa20a419243c9a3da0a0c9d091f1062e47bc1338f57016646548da81111f2a05c41e49141052a1fc451e8b712f2a2dfa1e4c2671eae16248ca95cf0df6143c8f590910a750a0e059831723de099c7ab8589232a46d4acd906518aa3e5408d8e7901660a0c3de87bb0f4e1e044be91db0792611439087f10b560a548a08bb711210f26ae783c922810c5e0599195236a0a84134826704b6443431a906518aa442c725821b308a2dc45c082450e1247c4124916f062e482a31ad1ed0ad24654acd91f127421c2431a916f0c0a0b84286925918d918d631c800b2a8d170e21091ea88c30b748324405a3b647b42cd8c1a821f043c9be42918a2249f2146c28f0d290266a369240808f19dc24283f508e61bd4136828d08c200dc3a1804720ae41e42bc82410fce231ca9f863720e9011e33b84610e8615e424283f50b0e11cc37a841b04da0a3404c838b008e10942148a550fc21fa43f387e30d661f04463926d0ec2488c0db8bdb2afa046c14d829102ce585c48585c3080a38a22e1ce772af64602202c5790bea54fc35e85450a7e18cc31a85c30a7610143b386fb0c2a573c72a88948ec329543f08579006e08a407b94db0ef6059c02a80908e8712141fa84730dea09b4146842520fa48bc12f922888c31bd424283f508e609b414684852086109486c8473137d0a362128429051a3eec7d58f9114e23ee47df8fb70ad657e431b8932851b10942148461206a41f48179039098e03dc2b78979103e536c3f08f6102ce1acc43a890b29da571c7f1917f0bd20cf4b0b828c88c3109421485790e863e8482b8f9f1f3a1af431b84c72bf2235c47088750fd6118400288a48e8715e421284291f921d0c81886bd24e11d0e2148a048deb11cc2428425083610a437a901f20363ecc80c8e1d1f311bd62398485084a106c13690d50dea41cc2bc8a550fce231c38a9219234257f490e47159c3a483a37ad07d243e48849b9921a8cef121433b842508361bd47c5907d1eea097c2398f848deb121437a8677084a106c23987151df23de412f8f768e2b3dc477b8e1d1edd1bd62428677084a106c7878eeb1e2a097c2398f128cef121421484251dc611cc767424d93de436c86f86bd049a2df22f7ca4f20f1158e342819914610de617c82f506c653a213cc5d10eee0e0c0fe8505257a0de400c86770b6e09a417c871504f21cfc74a846b1d4617bc8a98a4284f309a413c85b70ac63a5439f45639282158cc0b86f508611c562e88233237d0de6134806b06f11b661f7894086f300641bc82f102021b4c33b950c8da708cc71b97ec86f319dcbef87770b6e4af42828383196207e40fe8bff0da615f41198e4d131e44c4217844f09c247441bc46d3afbe14145ff92bd0b6e3a8c39f4677890a11f413492bd00320be42e882790b6e03cc39f8ea31d2a5aa437a45cb8c2e19da2bfc1e522f111ae74a80fd1d45106637597e682432324933401984d2106423581210afe005c2e5864b07ee0f6c24180190e29172e53e8990883304842598121002e106433a89910baa006423a848308fe12ec24386d907ee0f6c23586d30afe16dc13482630b96390455987612405172e5ec8ab31e1a46e474a870d0e8510662bf86d3003211d424181210b961b642598419002e26f41fb83db08d611fc24393ff0ffa4b1472087971565106600b847f0976545421b842d094e4b14052841914a258f474a83848f6f0294be34797a406098c3b0cc0d00451d0e7fe8ab32406243c62a46d988fe11d4241846b00322872220d0a51236460a090d313024107b630a8b9682434ba423586d308fe5fec24180190afe19642db8121087210dc21680b307f6029420c86a70e861b640f68dc716a6355c9a180d1088221cc6d987b70956448c5e341ed8b6e07b43b189db0dd61d820f6d13b03da2d5a36cc47509061b4c090843904d209b423585b70cb2006400b847f085a0fec97497fb086e029420c86a70e8658b4b2b94a90afe121c20080b30b52605436c876d03da44ec58d869324f2246c1068e7d18711b6623a84830da6048421c826904da11ac2db8659003211fc21683fb25d25fec21b80a508321a9c3a1962d2952121c7868ab312da1b646498b511aaa1e5c5e2891b1db23c7c6c1914092db034406d8af68e871d0c6e8896d1b1a2cc40688c9292db07b46a58b330d2639420f6c615192607b4b9247439b262cd4ab58d8e824311fc2418019086e15fc369801708d611d4bfd92e9090e09b42008269024216a4b538483003202cc2288d811b4e368c59f8bcf15663c34b16876f274615d403e4401840e278c7b284c2824304840598c7e824309b409080c925d211d423584870b52120c00c86590b6e09a43a18bcf156625b4b168575123647a47ab840120c925b66be8b2d2f1a35fa3a1c57f0da6) (q (ReplayFast.packedGroup 6 0x10e04090c323da4e848f881db04c23d5cb4a87e7118e18048ca91f12742020486191ed04c23d5cb4a87e324da383c8ed87e7118e54fc04091ed03b614fc2e383db0bc100de04090c3051e010c8f880370df6018c8f693a125ca600a031c0370086018c04dc6fb23e20204861826d1eae4b9495a4063806e018c28791ea80c70204861828f008647c42bc800323de465411e87e90f521f840fa8e9101da018c8f2842320123cbc3be4063a59a238c1978617041100de04090c3008647c42bc800323de0a3c1a980372012018cbf697710baa10ac04d91eb22de02fc2c8979c817f02041a991f10e1631b417c81010da5018e04090c3000647bc8f6828f30061f9c4638043274200dc80491f108564b048f540378102430c147804323e226143f081f500c64b348f287e90f5200dc00180d723dd018e19580812186010c8f889850fd21ea43f086b3012e00dc1478353000647bc07680c10efa02fc0d691eb257a107c55591e530861854a844043800647bc04090c3051e010c8048063003247b4c0187e103ea61dc8f28f2f0fd21ea406bc41f0efa47aa031c04301020cac196916f05ca0d4c138847f1ea1010e00191ef0102430c00c91ed051e600c3f086b30846479402191eb29da131c1e44043800610ac8f740038102430c14985db01ae010c8da8063022e47c400c91ed30061f840fa8281259a000c8f2842123d61c348c541178bb60a4c2ba811703ea0a04001823f0fca2304bdd4117917e5eea04dc63929ce0a349e4406381ae020486182930aea018a021c0d70102430c14985750086018e8048f2f2afd010e04d8f5700c6020486182930086465416e82eb036645ba04dc063013601ac804409b8102430c01880d7052615d4abf406381ae176c04090c3052615d4832803b00c6465462a823f0fc207d4140800d29b5018e04090c320ca00ec06b85db052615d48ca823f0fc21fa40fa926f0f82559c140827d259a40240068093013647940318181236a517c08b81ad15b6536410a816b1105060683281810372170a0c0c0812186419401d823f0fce20fc1ae41178102430c832803b05be517c8b781ad0582045a031c017008202048619065007608fc3f0881924de47c4141961323d245bc086802900ca018c80a82fb03ce226417c40d78102430c14985750656035c8048183062e075c14191e9220a53a417d808105f2430c8f8906510ce1f9c41687e124de4654167832702ce31540c08e110a6f0fc480a42cf81020bec86191f120ca219c3f0926f232a4e841368f5718aa098c88680ed28b65bfc2ce83e50f350a0e04090c323e2419443387e7118e0a0c8ca41d7862e47c404090c3232a060c19585db052615d41148e9102020b3ca2194e905b20b749618631236a0cbc384881d237a1f843f288c103ae180a167c1830202035c8048049062e47c404090c3232a0cac14985371d4a18c416780c32be6055c93b87dd04c647b229bc081218620743f388c705ba46d48f880812186120423b91eb2f9e47a218bc0812186060c19582e520ca00648f6857512f21f9446083170a6e0d64512453783060cac17290650102430c2ba9699079311d48f4431786560b948328081218646d471e82df0e5e04341ba91e9035a5a620c1c0d72012020486182930aea45bc19691b50306419401d823f0fc249bc96382c1a32a059c62a82611c2244341f882fd1fb5060e06b9009065a46d404090c30526060c0188f5700860bac8ca81b3a3e209b431c81b28307035c804832d236a020486182930aea08fc3f388c7030647c404090c3090225cc8f541d7899e08220c1c1d705d6060c5ff41af81de207a0c0c26118a9035e06b91f1035e419404b808121860a4c12187e90f5211fc04090c3006e06048f541af890e47c206bc0d720ca02048618037052615d40d742098d6a1aec35e887a83671f748f641af847e1f9446088f9062d035e04090c30aea0a4c2ed8037012e23c410481af0366035c43387e5118223e423891ea81af020486188670fce231c3f088750fd61fa41148e91258647a431b88f301ee2154afc87df0f165ce436e87650d1e18640a480d7115d0a0e47995f918aa09b49d042098102430c14988670fca230447c91eb006e1fa43e088ab08e247a2040c283201208248ca808120ca09a4133959b2b160b9cac691ed1eae096c8f893a10a9a47bc88682c122de18147b58ea505f6450419595630d8a559a160c2bd05fa002c160850d105261cc193807f15fd02061419009232a0444134826704b647b47ab8c55221a0f248b782fd010220bc19143c9a3da08248ca82db079214dc29d95c50c96005416a82fb0f4a558a29dd1ed23e222ec923861c8a6f082416d91952a3216cc8f843c984121ac42d993a08103016401a87a1010202143e080f51042045c2df80bd01d90e2e04b940b2c050a0e104919504d25e2c9d081d905060b6c8b7906501ea099c12d8f5718aa2084886428383b2419413482092f164e848f891ed232a099ca8c825b1eae315488692470b3201648f487f922de22ec0f342098506402410481d920c90c5e24091ea841308241338f5684130a0c8048269009646548da802f02e20c5c8f7820904b644341e4919502e247c49d08709260908261419009035a012c8da81b923d610848f2838b062e47bc8ca8171005e096c886822b00b2) (ReplayFast.packedGroup 6 0x48cc8bd9079036e42ba13ecb0d1c1a03b213ad84504a100a612884830746005c30484730466391438e802884a30e8c21484250b0e573cbb3841b09060bd447b850706a6594c1288e7b04ea1564b71828109f2109447b827c85032c4458584e3161109f621485872b9e10942ac827d1a7a34dc68b8391197909f65ce807f008d09d62fa8c6d1316319456d8c6718ba1b9410c932284a3109420d85872ece120c17a84292b9e23dc283965306a617d412880ed18da319456d8c670fe21b74990425191ee15645ae8ca2849f1544bb24243a0ee48bc86c9223047f15e4529422f8af208ba11ac483008d08261cb8030828f051c0a4878a83cf0f8c00141d7a0f6489c70e922c83ab0e5c95285730ada006491841cdac5a071e48d80028367169cbf484a90ba506be2be85c90d9a148a0c1d4bb24b2130a0c0c6711f8105b612582b682d72584941889d0f9a13a4b39829924d1045e34587da820357e443e97ea81af3e7c7cc89871f3903064cb89a5133502fe03f8a6e815f472438492328147295c735409b8b02174a01bc6fd10f500c6242800280531a8c2e64003804600a42188003302e4502014c03708fe00a401b803109024192018c1110102430c7ab80310016076c8ca93a118aa01f201bc003228200dc2f88023085900de00180fd228100a600191410146008c8f7800b23da08d404090c3008237140e381ad20ca00ecb9587e124de00dc8da809b085a07340ea8583005203bc6ff816704c25bc488683db232a5414190853681370204861802323de0a7400581db00064504210828b23d60cac3868360806f000c8a081c720ca37140d680a30082020400581db046a430c44c81af0051008e00580232742000c8a0847f0131008e05f80370046002c04090c30006450404d850d015e46d406090090536101406b826f050e0b14a8040d78102430c05791b50182402414d91950136008c286800b23da02fc0019141256e098488694032a0a31dc1ed82fd22de0d14716946a8183000ca369140817f000c8a08081218600c401d90651e5e071c7ab40af8136008c1b1850c8137000c0979140806f008c00580811cf24e8400191410a1a04bc1a3834305e1008e0058003228200dc0118e79150500deb6b96a92cf602bc2c2842f0e565aba011c00b23da020486191950006450495b85e9046a1ddca36946b302e115c797801b089e2804c0f858523b6166c32291f08017000c8a0801900161ac4011857d0136573a011c0810006450400591ef0046430c14f9009053a46d4b548036804747bc04090c300064504005801923e2008c05180bf0c7245bc40e87e7118e3a3c3848eab236902fe00c91f10102430c00586b1237a000c8a096a9001600648f88709236a00de4b7853c804703b48f7801923e20204861800b0d62402479780230e121c0c37e91b50c9a00648f880812186090c3f086b30b6e000c8a08e910c7218cc8b7887b067a1854145956d23c9008e8f7801923e20204861900904861f9c4638e8f001709b4005801923e200dc2a985a70b52008c8ca4043a1a6058a01bc2631eae0204861801923e2465495a87e10d6600dc2a5800b23de173c01180032282605c14480fd23ca006cab8900880473d5c04090c3256a1f9446091ef0006450401198172d2203f48f28ea3236a176495940378102430c7ab8031001647bc00c91f1000608a474885d304c60f6c8868059232a22dca5792b5042a05b43f083ef0bba49bc8ed90150b420efcade825106064f5406d881512060ff2005c003228217a4bf6850f0131000e04090c3000647bc8ca8037236a002c00c91f10af2018c021979d04c609b41ed910d1eae382495a8c550fc249bc1f7901506420bf428682dd22dd010e00191ef006e46d4005806304da010a031c5a50b46307cbb840439eae000c8f780812186002c00c91f1256a1f9c46380310d6215e42be8dab0daa1b3437d87ed0bae198431c91e913da45ba005c00323de465404090c323da076c00586b1008647c405f906512f2294c3f087e723d249bc416806305f649641938c552ee253c4130901480c7018c8f68081218602fc83289790fce231c00586b103b6010c8f88a5323d2079ca63916e80c703048ca91ed0102430c05f906512f21f9c416800b0d620bec1938c5504c2018a060c043017e0204861800b0d62076c8f8906514a60de48f44063a3da020486180bf20ca25e43f1926d0086018c13740bf88ee47a402180bf232a020486191ed23e222943f388c70c6e54fa05fc08100d63cba021c00323de00dc8da872d0b0a1b44005c00323de465404090c323da00dc8da800b0b0a39048b78043017e1434175826120ca3d5c07a94fe817f000c8f791950102430c01b91b500161614720916f23da11d48f480fb090e41944bc87e10fd220643e097ab0642145a021c00323de465404090c3006e46d400585851c8245bc8f681db045244342cc82fd08ea4b0c8f486432f56206c3ca925d0fce151c12782753005002e8ca8081218647b40ed8037236a47c49d0850d008644341378063116a22f400587eb22de16542304063806e46d41b791ed221a47c400191ef232a25142cd93a10102076c1ed806323d200dc8da977129de52ec05f916f0016235ca6340bf85ba0de2031d1ed232a020486181db006e46d4529906505ba45bc00588d72bf1)))) (q (q (ReplayFast.packedGroup 6 0x29ea3bec01720bd1d8600b8ec08e87005c4eb4741802e245a39cc0171d6d135600b84d48e5f005c53e472b802e28a207fc01701fd1c1600b8e1e8e07005c6f546fd802e461a28ec0170a391bd600b8f4a8dab005c93946d3802e1d02362c0171b351aee00b89908d73005c39c46b5802e3b32356c01717a1068600b81a0824b005c092431f802e0c7a079c01701e51a8e00b8dee8d2b005c7f3446f802e11ba33bc0171fa919b600b8a968cc3005c356423b802e08ea32dc017213d195600b8edc8c9b005c5324645802e4dfa321c017147118fe00b928c8c77005c71d4635802e4202319c01724b5187600b914e8c33005c52f4603802e3ea2300c0171bf517c600b8de88bd3005c54f45e1802e29822efc0170cd9170600b85c08ba7005c50645cf802e28222e6c0172f85171e00b8a028b87005c4f845b3802e1c122d4c0171391169e00b89bc8b4b005c4dc4565802e15922d1ca4b1ae516867828ca68b3b0d9491e89fc8b0752ec51684c28af70994063457580e603545818cb51a46153c11345738b0a51744f88e868ab30b8c00a96e480bb0bf402e91208aa339eca6f4319863245c48b683e11e6d124e77282a11f1903e61bd929f11024cac42996ff14c6526c3fa873301f21e2a204cd212c690efe5c282731741035664485590aa2308c24983bf1b1a03546c38573166644fc69297610abe08cc6b1840906aa397c6c94573991215446118d9506b60efc6c6876901aa361ca49913f1665157e34289288ab3156406a8d870aa2308c1a983bf1b1a02cc9c187cd113a084cb98852c8ab32ccc06a8551077e5cc4249913f204515462a898451b29154664484930aa234941b689f28aa30efc6c68baf042e03546c384e30dba08742498b331a4a04fc1b68a411ac64b741ab889b263e20cc32c90ea89ff01ac73d44938a22308c599850f1b2a0efc2a88d8c877f601c06a8d8718460efc1128d9481ab13cc6c685591b2a2ccc2498d7f0aa2308c27f83651912358c06a94010f5a4a7cb8c8ce281ab2ccc6c685591b2a154461180b301a9124e27d85591b2a2ccc6c68a6b14da124c9a98c230eb2358a2acd1491a49154626480ec89ff13fc4a444f389e623da2a3c01904dd14fe24e8c168a7741241508f928a6f18ec31f851e8a474ff48424517923659aa248d19d232212446db4515a1da2d8a27cc5f70cb5128ec0284c289134ff478882e905ce0b6c7a18f7f247e3be2231ce8d1ef9118609988b288af4d4469f8e8b285900360068093248a031a218c0170082164c50844058fb6226a1fec13f05f20bd41b48e1a87bf088470943dd867a374a051c0a31d790bde20e80028567005c6ed936b01b10a76132945e85174c4423a90d6843f22fc43a8a3b147d04f6883908480fb098484240439fe6047410f8fb50af60e5c79782f7027a01f454d826d05ee40a409e811d043e3ed42bd83971e5e01f412087e7105a0c8c17d8a9b0d62005c41f8edf05164044a8083ef0c420acc2d38fcb302a409c17e8fe900863ffc1be8ec9067e3e6c029927501de536a021c353053a1c2402142f785ee047410f878d1f690bde08e8397043e0bdc7ec83c9b02e10c217bc21f023a0e5c2c283c905ee573c3958098879304741cb8d2b0e5a157c23f8ec085170f7c850421f9fe609a4812811d04ce096c76f98651f9504f609e8ff30642087c08e826704d2096c76f902509123f2a09ec13d04ce087e7da891b023904f608e83971dbe04f47f981711f360a2c812967d023a00cc0f9821e85173ed408e857b003240a495a87e7118e11dc81495f92041087e2439028827b04f41348ff320523b7c08e8397204a59f435c811d006657a43c8413d9dbe3fcc0b884871f350476804848520123e6c24190092052087c7da82671dbe04f47f9847d08e605c4811902110fe18dc07b84c7023a405c3e0841b11be2414813421fa05240242428f9b201211f42398a05204507961458bc283a31624ac2413d82224d7c01782671dbd04ae07b957920b503560cf947b0a065c0c202841308ae177c06a95eb0e9a1d5410f812b027a490c0f284a3090a121c26184372fda1b5a09ec19f0a06115c2ef947b2e06101420980d52bd61d343aa813d086e34acbf686d707f904f624283c88257067ca3d85032e06101420984570bbe03541ee95eb0e9a1d541e48485086e263ca6692d32ee2585413740d58746264c25c88430332005c4c794a10256074409e80d50841115e281819f08ee0f22210cf6907f1101628192a108e610ba1fec503043e5c0c261821d0a06118c51195ed0eaa067c00b89d3122a0354251421fa8fe087c3a684772bd50f76281840b2542474c217847b03890f2610e81de877f2ccc07684e7032206b410897a1227e1f3c92a93c319c50dce1bd83dc86c30dec06d971910261e3a1aed76d1add0d1e28a8372868704cc7fa432fa1b616b486f432da3fa484c889839d20e50c9e13a859a862f258c8fa83e323b90b9616781b72b4a046c23987c123fe237c31b825f2a7e484a167cf6300623c2477c423580e608d2160c3f108ae127446c42b7848a27da14dc3db051b4ff40014289a3ce3d547009062850f42649fe91428507000c48d90d884eb01cc133823484a30dfc3f6402984a20e8c01484290df6120c17a8587002e09d421286091fce4d7c2868a9b149a09f42df90db2456) (ReplayFast.packedGroup 6 0xbc62fa80d51606348c48f8d1e835306a425383a3278108de6e68a991b8d06a60d48483003208dcae083f905a612e470b42d39cf21c84805851c846f06a42a380190906076c00183db08ea0e64423916927fa10ec40c908513aa4bc20d4c3db035208dc68d83f70593000c8b493fd219d0b063418fa0846f06a41ed8003046e0fbc134920327fa1fca11bc1a907f209bc2c494e319820044009853f046e4b4cbb884b1095e0dfc0cc42378a7e403c2c887310e3a1c9c60f866d2a4a08dc94b41a987e60fd40d441838ed6189a014c397006200a2037c06f056243f2092cfc112590436011979d04dd02a6ae7977104020c4c686837f1c41008e011847f03063f040118481021a02a4956826d04ea099c7178a830eee22ec84782c10a2213ec2cd85748047043405492ad030609b413a8023024a38bc1648e1105a60df41bf88bb24763a4cb1e81de8593043405480232c2e4ab4133850528d626d4a2f8f50824b04340c185850da1008e086867f021a02a4956818304da099c011944f1f823e0a011c10d0d620984136827504ce0194011859b27fa148c99c90da821b02a4b0b92ad04c209b413a8267098652ec086836b0af61ab417c812505e211dc02f80652c8e1d3c3ad87bf08a22714bc382c88d5b15ec13380a9021a098426194bb255a060c2c284870cea573c17782d92ee20b0c0c180a92c2e15ecbb8945f0be115ee0c18e1704ce09d4136857a86d711fc8b9857a821b098405484c329764ab40c1826d04ea099c7e0810d06d61204847857b8a1a1e6c01143958b7e5c4a1b5c36b04ea099c141436b821a02a413084c32976060c136827504ce0dac63c839509165ef403293570fe213a42cd8c86872b130ca5d8785087e0ff45ea436b821a060c7e080a904c2130ca5d92ad04da09d4133836b08ee126484787a486d704340c1826d04ea099c24597bd00ca4d5c011859b12360c9e1868886821b060c0548e1104ea11fc3b040a98306098405485852ee23f0425e84ab021a39041bf92f9256104360c180a908fe022c13a84610af61d82054c08b030a09d4133832705f20bd41b6857b072a0dac086877d08e202a42174395864e061413382f906da0d8c17a81831f82061c130826d04ea427473e83950b36008c8ae8465a7fa0c321b5c327030a099c17c836d06c6060c03985f508ca13841b580d50a26185c35695cb190d1ab630b86ad044e1dbc59b9857163d1ab630b8d911ac21d9cc2b451399ce33846268af5271e2fa21b5c20303065dc40c3826d04ea0daa232c18504ea122a1b5c4ab1c0a166a193c32701aa32d45818d2327ce317a193c1832ee23a0c19343478b7e09f2193c26d064d08d68a58c5e83071824305826104da09d41338235255a1ab41a386950306130c2898477093211941b587a58b36267a289c6892c8e5ef21a3c60b0c1208d43569617255a143c13398450e5a1a14743945f136a5b5c7a842358a1e09d41338185011608d4c22872d0af610bcc0b8f50846b022c0c286090a1e182c136827504ce1a543d284230af60d1c28984ab145e08d434647a584da18243058695030a143c13a8267085e02a43be802302020434346879b92360c323cbc1fd25cd11be02292611c0e0054221846e8f2b4aa4c208b77192a0c8463743fd8a220ff2332c4e3269d009e013866510851e3e6509489195d1c6630696af1cb902ae0558e2c8d9310a4252466b966233846c28d610722321a323c66b0e321474135456f8c8e322a22bd81708ad1346809882485ef58d444f88e910461db4190814b0616420c60595b2846b0bdc088826d0202098411a42f784da13443c8423584ce08d4129c26d061908d611a825308e615e4020800327fa477c136859b00ca09947b3425384da48ca11ac235223616648d5803b114a1fa442787c10fc249bc132856f0082477c7b3805500ca094c9038321208e046c001823f835a5b6a11ac03b114a1fa4427856f04ca010435e91df1ece01948cd89a708e6000a080c267020217bc186878f0d0504061338005046a436486f90d721b615acafc80f711be04043e0884f098e257c86a804312560bda11ac267000a293c2b78267000a1b2401d88a50fce231c3f4884f0ade099c11f8ebf244e1e54021960b046a000a3cac4291256000a002d07d20ee41e483a90430ad657e446b88e110ea1fac45295ff000a4d7c00197eb083a3ec23c8c68320f10c3618690da8f1f099c2f7856f0d921af48d18e1d23491b26914922f2d3206b40db829d00851a0e84d9056861b4394855410b9616042c57f417786f6033c36440d383a60362041cd43010623bc4538b1d0f1e2d6c5aa8177157a20ac06985bf16b105de5aa82172ce22d62041cb111a862d541b68ad7163a1e3c5ad821301062af45ac868301a712ec59b408396b6350c5aa87c9104e2c743c7948702960c34185821702ee01643c8802f01ea2b5c58883631656063c43b894712862bf45ac80d30d06020a3c8c36d16211e3e5ad8321157a2c443c78b5906da2b5c4538791096e2d523c8c2132ce11e3e588836316560db456b818f16b22bb41a98afd1076205c139970f13bd1bf677a86fc807f46dc01f8c828ae7319ca858c46802f005c2b94127802e049a127c017049d0ade00b82b68f17005c8384401802e1002087c017021d0eee00b83ba8ccb005c3324781802e)) (q (ReplayFast.packedGroup 6 0x423c17d800322d231a45c941af80c613ec0468089035e50bc99a864c835f5dc427d8fc100c6023404485cf0b82009c02283a3035e10bc209863b09a506be031977109f63f0404680890b9e17041d1826d09ee0f6c03581a481e7018c393836f0b520112037c5d10d29018e037857d01e6018c2e98e451b5618243a18467035d093e2fa80d50c52093c46688850c8233746af8c1d165e4e9c642424f9a922c4cc058cc4834f346468b8cb330162c02079c06f003213ec079857d2ff608cc306406f804613ec0379467034e45247e09771049e130cb9186b50b8204e4c0c8a20849f13ec3bb838303f2170445d8a830d6a288423b84da834f019c49f824f098501be01184fb06fe069c39686eb0c12182c1b78695008a130c205846709a2049c0378602834f13ec011977100ce0b4c2f285e30bce5f14a1784dd08d20804101835d09f60b4c2f38fc10bca1374be28469004609bc16b83ab034e00a216bc02304de4d9403385f503b609dc2cd842f00060bac33f80d509124ff460c80b307323c342e242d380ce008c3068d2b0b0e1624137936504ef008c001859b09124ff401990cd21b60c346f042758cfe1ddc13c85e883870bd41114025926a17d40e1802502c6276c297889d0f9a09d45a6948916b509d69a390f31b8100960e18025139617d413a8b4916aa2d445a28af728aa1b74348837b0c2e15da13ac935017a09d46808db51b7e2f241bd80cf029a1f5a13ac0bd139624d42fa8a4526f636b469b8bbd19ee36ec6b5814d11aa0d8c3918d85031644040cc40259396070c49a8fc10bea14bc44e87cd100a009405e934721e60aacb398d391b8608e46b687170c0e196484740258bea24d44e5852f113a237413a802529121d1cae58b4a84eb17d457e869716b1070e49a85f501da070c13a827715ca52245764277b0861a5c3a3932318b109d63b589350bea327464c8ca916f62b9c0c8814d28aa24040bb8c5283871e3c65341639b96371c3378b5281c3019c7e08045004e162431a83c32ece1c6410184df07d2538c21784e107e203844f182390bea14341c289cb02c630246028ac3269e300a0b1c93502c602f4155880b11461f4429781c3032234da111c0e100ce011401383ef07d207161ed81a482c72c4458494891615038603384b92b1e019c70b850d008a009c1f483ef07b6119400140a984423c7c0c493590b49019e05480e1096a01148df80e12ee2058c011967b1176019c1374163a37e0384b3d9771008a162430685e704ba5daa070d1bf01c2071428682230a22058a111c1c70619058e022858929c6563c0b141c5808a161c2148425090a058e0e2871881c303842868d43237e17d4011816301da342c1ca8c6682c7058c69e8b0d1a8a06a62648c0482c7272c2fa85bf0c52234c4518163293e344c56141639ef6300c5858d41017a44741ad807f0086472469b8b990856108c928898881c301142fa80d518be349c0b18bfb01c243b427a8d2282c72c0c62f80d5300e348c092d3e719690386635850c815316143688e1681331c8439387710b21011605481a901320114393895720c102a61be8098808b06a404c8125008a02a42be858700060384ba6816327fa437c18681f321b50696001974d22d24ff419741638b0e15f42a6854903520f6c2cd91330a85038602280a90afa161c00180990352153409296271176143418693fd07b644cc2cd40a98c1a179c054848500d6367a054c099035201140928fc106fe0df4b57860d02c610940018471034a03843cf82d51fda02a428681b304da1e6a0d9c1890602246c1ed90ab21be410c86b8de51e21038604c81a906fa03820d2c0992b9e5d9c0d48fc12d5e0dfc710847106fa127441e865105aa0694b45914482c702640d4837f1c4218342f38163093628ba0b1c1a9013201140928fc111ee0df4b1c97710916528413a91bf04ee0bc4167912d1f7a47fc70e89ee824b1cb41114099813204940a1c4b90b21049609281630b0e15f47e09771035206cc16a801d07aa050a0d9c1630b0e15f4899814282c73f0404c804503521834bb395cf1fbe06cc0b1847d090a10a428341b38b221ddc7f641639f8206a4bb395cf1fbe44cc8df8142824b011404c81a90a1e182c4e781250dce169c376816305ae005401082570695049604c87750e6d026602281a90c9639e423f82230a3a120c24380991ea206cc09242239cf21614b5785572e0906ce2148e7900320fe425c80891c2e611472c84310879049600c8429035204940a1c59b257a0bc2092ce790c961614899851d2b9e3f7a022c58903523304009801504b601142f397870c1a107c4b889ff040207ec4ab9452808b06a413481b305a6330400a801300221624022958f2f4e538c217850f2d5e5dc4bb38125095a050c111874b08420c02169c1a92b1e16240228cc1002a06cc13494e300260044bd3842f0a1e5abcbb8976725a6049429f81430e961084c0c84c28367096c66080152f4e538c2c4874f085e1c947e0812505ae02a418e41a99a8606a40d982d30052000c00c802305e23d8ca66854685a706cc00c81a90046120c0018cc100220bc47b183d505a65dc20d9c1a9004606cc13497a72b1e000c17884912e6d06ce1b581a90876008c137857d036510ee0d480290046000c178891b2c590dae0d494cd04b600a417882630b35) (q (ReplayFast.packedGroup 6 0x240e192a3091612e42c8837d06fe5dc401480250afa0fdc71086af062606cc00540258022005400283a3038900561b6970c800b00440048049000a10948b9836306fe0df48df866904ed0016008802900920014214806b1cb250fa002c0230012001424291bf1aa6008c00480490725001601180110052002402482f903860d8c1bf837d254646fc00a86690916130c20d86b11f0617bc714824d000a03bca7f80468023002402480190b0a19fc23f84870906573c012802309865c8c4f1960930560554029801101520f4c1c94053804600240248423271a5dc41e88392804b120c243847f0012161433f8475003219641ed84bb10865dc4b5785e7004a0fc42f8808d04c2022422580b30056014c141402b86da00aa029c073001201242fa83c51946522c1a489cb08ba05e40018e57278a246cba6839b065a36bc67b92f1219a42141d78846805708748748e02804b120c00c8547004a095490640258a8e002442185e70baa1614b5797710976573c241848708fe19fc23a801904b20bec303802b12760d4c1b6802508724f02012c24b27820f6c0048027162e113c1d680b31cb20324029916908ba0024024806d02e23cf40478025132a3d6a047c00900920f14651834900de03943d887ad110a4a7ca588ec519e501b601f80dd12360a2482890692666419a029ce59016600240249209291600949558b6916da4d3c5b3402b8a8e0024bb882590c0e210c2f385d50b0a5abc25d83db2b9e120c243847f0cfe11d400c865900920b7c163862f061e1d8c1c0802b0026342402981ab01661fec1058421087203241d6806d1e9242ec2208a8720b901b601f8009009201b45f5808f01be01bc651828722c20a3c06e90c521c2439c2908f1481bf00241f680df12360a3c4ba40df807e012406e80df02e242b47448dac81bf3c547878f131e1606e4263812a81bb40f481f90410736027442f408f801201241a492ab050e4584147904502e23c52037d16330b501b62fa80ed152a2aac0df95dc80570024bb885852d5e151c12c82c7090608ec9e0402980123f0200ac2210386278cc0c8e7c802304d40294009835e0dbc0d780152b1a1cb400883a307b61c74393860b0c12143c49480090d7615947528525059100260368011035e1cb41d1850f002a6114035842f081e24a41be871d06a6182c304804900de00a43ad860f088e4a5c081800907f206ac2db8a7f0a1a0e140d3802b0ee6023c13e8de31809023e2fa95cc805734f45858cbd072234da014c0110c1206bc30586310e3a1c9c30084bb002218240d7872d0c1601bc28783a312522f8400a806b2b1a0f6c37d8385011e61e47638ebb1fe1005600884bb035e00441d1836f002201b430580150da618c41ed81af0e5a182437d802907de0fdc36c82690a6a00fc211806f070a000c3c4866680530044036860b035e1c74393872d0c12143c02494a1038a4b14237842e802b01b400883db035e1c74393872d0c1618242878049040e037c03783a329424a8c71a8a19002a379c10286bb09ee0b2200ac447089214d2008c1af0e3a1c9c396806d0c16182428786fb00460b4c00880dd256e4a14c2280290986005435886950e721d0c2db8269088e18c401583cf021a0e5c2148473023a090c39f86670bae2782086c6b100461bec91c402ba5024b52014c06d0022008c09340158a1e06bc3968929308a1c741a9860b0c12012426186950e7216dc307810c80230b4c01181af0e5a0d4c036860b0c12143c02482b10c3e0df44729845125200441eb801504d256349628cc12f4e1a5401584c30566059c11a831723c637d418c8ddd02e606dc95783330fe22f8c5618c05066250da00ac0490a1e06bc396806d056224a40148013308a00540d5802b0c3e00441eb860b0b8618c4307802306a6182437d938d0836108c53a84c30d621a542db9239021b17d406a866b0ee65872014c06d0562187c00883d7035e0df4396860b2c023d9c4fd81070ced004603682b10a1e06bc3968929308a0df430585c30c62187c3ad82d300461bec0248011003a43bcaeb80d919820b447698bd3021a00a433b85b70d623a0422a9239049d0ac61698023035e1c74393806d0c16182477084510d464d9415842d386de06be03681af0f2e182c304850f0c8e1a547d6897b2f9506be0d7926285674a8ca378688835f01b43cb86090b225f5c30e406d80da24fc28786090c16011403681af0ac6130a0d7c67b17ae1a52079c50f0abd02660c884e5259d01b61b7804480c730b4c208c408093018c024814309f6018c024806d2ee23f042c285cd08ea1782036c06d008a02642d4406d8d0a1bac7f285908093018c27d80f3074601241f883ef00d2102c9a9842f06fa01b472c8375035e16248eb860c835f13ec03183a3081610bc035935317c210e4bb883db04de4e6401f875305f612e43a085670b0a06bc15982410fc21f9c359882d05a638cc89442d385120c94a8483c08567431c78590cb218a40fc85386bd02e2495a0d7c03f27fa0e6c42388510d6620c40d790a92a1242320d7c03f064a0c8c3c881711e2e16b478d406daee23f0406281cb06da33042e0822280d35dc498183d904de004400d806d00d207440e980c6809313ec03180f307463f041ed802709ee01149e081af07f2151c35d898f1cce17940d182b30092) (ReplayFast.packedGroup 6 0x38947c74045800a12ac25480230012002ca458a8f0a9e0d2403f8f7a804f00142538005095200243f8803901da00142fa84ab008a1a5c62685f501da002c00487f100723b2c45088cf0c52009c2df85a0808b03b46438b7b194e2b9c46a8c528073084c1088ae6804f03b434b97130b7e315a004c00b001200140138369033a5a2489885870b0a16241fe402780163f040d68009000a04bc10e836d2f2a4f643b187510a2204fcb7d93e9106e2114255813b0166108c21480c30b8e113c330805505b20bbc134823904ce096c2538003224a3f741c38027233a14248c892d701ea00f404e9618804f17d406a8cdb0c56234c3da80270806470c643402781aa17d466d862b1196201446988a30016014c15383bf2c6a36441ab8d60802f129c002400b80121a14004836f25ce07f40fd820d04661bd497187750c16182428780050bea01440cc97dd0046057c4ff826f078e002c0ec84850062010c7ee803900220a540768d9d0f2a5cdc64340118a1244ac8af85ad22b5002e305850f00120dbc97381fd000a1dd402897dd078e18240fd815f13fe08cc37a92e30332008c39b86eb01e60834c2282f329d24c040108e592f0e0d440218aa1126e38a400582950f22457c8ad8f31248e455a005c5f500c630f2004c00500121824305804500160f2c2b28181000a00240228609094e182c00583cb0b4e0f343ba86a30932143c2219573089261142b2849f0c7e493c39b8657009e0df4082979d1e42082ca5d81ab04b6028421783970956121408e85ef0a1a0d1c4cf400b800a0024305850f008a09ac3ba800b00a21e5cbee400b800a0024022826b249e5c04304860b0c7e1c7460f85c302ba0b447924009808a019c1e18026800b00240028067008a3f0400596af2ece1c640fe8011002e155c7304017800a002403382230972001400480671f820114005871903fa009c00883e9258a07441a9851101c1004602283830e9e1ddc00b85908017001400485850b12088a002c009000a099c2c496af0c1a5dc42f3800b00220db4bca804708521094bb6834330c60662023c01106da4f643a787632f2a0014133800915161624b5797710c1a179c005825b048a09a41d68fc1009217d4bb684170b220adc17682e308ea11fc36a810f008e03b42018fdd223e424c6488c9709c6323a023c00500220db4bca80092ee21624b57860d0bce002cbb6859105c63f041338a8b048a0bb423a810f082e1b549ec876305860eb42fa806900e2447c0238b8717464cc45dc404780160eb4008836d27b21d8c2fa8071223e011c002979500125dc42c496af0c1a179cbb6859105c63f0412282ed08ea043c3a78417056e08540408cc705ee33aa040c00b00220db49ec87630bea01c400280092f2a5dc42c496af0c1a179cbb6859108fe4f8cc314071808e0044002800906da5e54bb885892d5e18342f3800b2eda164423f986301660b8c7e08267151609141768475021e105c36a93d90e9e0adc16183ad009235a40388b41157a2d1c4378afc80e301c45539331155901c60388af105ee2bda038c5f506f6185c03882170e52610459c4071964a2d241ab82a880d30014008836d2f2a0024bb885892d5e18342f3800b2eda16441718fc104ce09141768475021e105c36a93d90e9e0adc0248d5100d22d6459e8ab915f22d445a5837b0c36291a034c011043a0014004836d2f2a5dc42c496af0c1a179c005976d0b2211fc17681e10316618c05982e31f82099c545824508ea043c20b86d527b21d3c15b82c304b609a47ee806d2c8201a446180d119d901b65e68357174d01a6b20821511861f641bb8cd4808f0044002800906da5e54bb885892d5e18342f3800b2eda164423f986301660b8c7e08267151609141768475021e105c36a93d90e9e0adc3b182c3075a01242fa804700a6369c6e38b57046e3d02029cba9157e18ac46987b500a62d6c594933115f5014ea20850a808f17d40768403223e3252015c07f069100a61b1837f06fa19a2008c00500122a2c2c496af2ee218342f3800b04b609147e0976d082e031c25c85f100221642005c00504ce002c00c8e07000a099c0048a8b0b1218342f3800b05da00ac014867f098500ae171858905d203fc17680190c1a179c7e08267085210ac12d804b094a0fe430c8fdd1d0a26c487480710055002e0048fc100160db410e96fb027e14442148a888023004416d8654802312e40a186af04a1002e00282690016099c703400b8016001400480490bea09a400884e1084a166c06a8cdb2b96321c6c88d851842447459840298442278c0c48f1f02aa02c411840118012001413485890c1a179c13380490022059c014854f0d561b2435282e5225900a67bc922f234a48049158e0f0d7a22f4418832880230024002826704d2162430685d51516012426186b10022153c7bc922f22b24694900922b1c1e08b41c485970ad622d44cc88a92a6e020401886371c9211cc83a40118012001413485890c1a179c13380490d5656943648fc50d4a0b3c239948b23fe05c412f8f6c8017001400485890c1a179cb57844a800b00a40088015000a12e42c8800b05ba120403583a300120f6c217898f1c0e09841644029801612040a0812d00220054002806b097216441d1800907e20fbc2178069004b110c11d400b8022005400283a30092))))) (q (q (q (ReplayFast.packedGroup 6 0x1f61b78a308077310405e8b56801b099c00683f5053500361f883f507ee0f6c0488003001a43348558f2f03b6165c82c830d007601f2069c005083e23da048c3f721b5017600180431e5e3e9c503813c80832adc9558abd09c62ad2019cd430009003601b83f1219a003400c802703b6000c1ed803304c242ac842803b8032436c2cb9059073e211c937805d2dfe428c17d83210f260a2c8214037801a121c006801921b6410c01b8091007500de03296f102ce0464ba69043072e003400c81db008209947b380ef242a21443e180368123410c1328261210a04641cb800d0032076c86d8041219a041c08d809100c2017c06990ab073a0bec17e832121464c448d990d68237410c08c8397001a00640ed81670efa03bc1c7945e8233009c00141078032166a019c0331e220034243974c8077009c00181112e9a16dc2cd8de1219900de9298118801b003486f806b04da436c2b58037208601041cb974d00760f6cad185bf04ca01947b396f102ce061ca7290d729e22b240838445024500ee03590df04da436c129974d03e500de01b800d801a000a01bd0df04da436c2b59043072e00ec49c884d1092231c9368037215500ee136804107b6166c03282652de23d9c25e84ab030e0c3434695871c56041201bd53f0d7a5f02013c483001b1214006825b004e41f42148427083a485c02690df1d3216543f086b302aa48bc8af811b29d90036013907d085248d401b90df00760134b9587e10fd21acc3e0800d004e10a491a841d242e1764213922f080e046e2638e9e806f009c88d907d084e48bc20e921708525e9c13391ab1efe05c4757917f05b611cc05191cd245206e4263811b1a6613ba013c41d084e0134214802704d2076412d82670b1a00dcbe484731f7a05e42b8870702625ce446b887502be058c51d815d2425058e83995c720a5057651d9247233d04c683a9225234645dc0ff9114806f009c13381d904d21074213842901661cec05184731f7a0e8c098817902e6099c0bc857101fe096c1cb838d0c6e5ce446b88df112e05bc6548a931b9200dc0ae84eb09e2133c1d684bd098a0f940b1416f8ae25e9cb9c88d70d66099c0b78f1f13e612f426c89db151e0d2489d95ad242505e683d922724623df492391a882df05bc0b9d0751eee48948d191c50d7a05c40dc85411d7d05be2b880ff071a18dcb9c88d710ea057c08f816f0286250c5ac85f9099e22a42dd8a5a82df01fc4b58bcd0bf2133cc0485bb1151057e77c8a3b1ed905765498bc916aa01fc7be8f7b1eda3ddc4c38f228263109c47b4037953a596c8ff82cf037215c4b9c88db09e1009e2428427009a10a401b81310d82436483b8593035a009c2399222826300dc213804d085204c40aa8f18826300dc213804d085204c42398e1d244e0a4c8ab81558aa2164a098c41d0a72435438385d908e6435c51d84c710f2218c449840709de024c11f4037883a109c01b85392086436486a85710e0e087c13d403788e6109c21481d7084e10a474c841d01da00dc383815502ba17648c5813107ea04020aec71520e50556383826d1e1a5504a7c920e806f08a412192231d66484483b823d0ed60e3431b85d900761f8426788a9231616e43478036828f35145888d4130de34ba0a1cabd0bfe2ae20a0c0ff0bfe035209dd32f161503fe07f8bb101ba12dc6c840ff9a4e03746c88b3701aa4af4646836306da03fa09ac3530379037659b869901a9015e3b795391142233c92a889b10664a7c453819109ca08641bd8617019e05dc76292b930ba089ca61959100ae166404b80b90ad20374058412f8c2a172a096c709239104ae06782150fa9049e6578a7316b5047606493fa821f40d4815816f1fed043624391b08207097c7c440ff842a309c6b380bd273e339a07bcf49239246248ea905d248e473a079c6dd231d039601680750f05038605e804281bf185c067837b043259c49c593e70d2e602c037889b114e01d403c929f257218f42ed809701ba031e7a980c70671037643b87332ac6051c3fa40c7819e063c0c6928a8163176c04b802d010a1dfc3cc879d03ea22a479682bf257502761fd985481336024b3887490d8d02561fd865c811f1a4460381f100dd02362748531113a23743e6889b1066229c3b48377226e529c0c798110dbe49a405a87130c721e1c0bb8733019a0e2a044cac3180a4f9c5f14081800a1352038c0bd013101a697392b903f22c3a033c7b30a5d018e3b68efc80ab05fc1dd40238a96008a00bc54b002d014e03297be80a3059c22e404f8066365a024d3e70db5011e01a8094808b0d540e040278af25a62011c55b0e5d005e2a987028017080c36240098c662a02002c017000a002c8df4005802e008c00580272ee2002400284a9008a1bcc27d860d0d6a16142c480031236145c19340458046009c0228049008e1094242847309063ef2024c005095612a4004800b0bea035460c80490ee61a5c28940498012002c2fa8d911b0a30845228b30808f001401197372b4a126402381e700063cac912848108fe41e46db80f71245011e00280232b4a1264b9b848d008e01247ad8f59090211fc8c88db701ee18dc22f887d2a7d012600280232b4a1264023848d0ada3de47bb842b090211fc0218ef91b6e388cb054047800a008c2468f871eba3e04240847f1dfe) (ReplayFast.packedGroup 6 0x58d445088cf113621ac94f889f110a057c4928921021617e42fe876f160e2d840a694b100b62bbc1bd861717825c5429b85b9115a0ef4c22886327aa036ca598ac32d8e53b2027c163018e4f9c5c180c7024604ec1d9804f2f1e227c44293e70216143403f8125196e32e4a5883ad02c6048c09d83b3021601cc002899f1c0e008c134846a824b048c09d83b30a1a031cbc788a1119e4954002865d280207b41fd80b30a360492027c10b02c6048c09d83b30a1a057c2fe80c7091a5e3c9f3889b114221ac92a88cf17ee01fc0b68cb7295a5004c1b81ed10da0a7ca6e85dd009e42e4bd387f682db058c091813b076600144cf83c3308a008c4a0846b2c025f1c59d410b82de048c09d83b30a1a031c0b18aa92c6a226c94f889f110a1dd4085815f000a05cc7a4829702da2c1ca58850f146219c47a28681075a006437e82570d7105b6577816d297505ce00684a282df048c09d83b30a1a057c06380051cae02cc1508f4904ce0034136812514ed058e09d8123127d04ee09d8163018d057e063813b02be058e4bf8b1082bf048c0af84e1000a4f7c77a80c702c624fc5778fc31551058e9f398451e062f8c2728cba82bf031c09d816304321dbc29893e1198600140af416382760014588815f8a1e48b209dc5ff018e1bec0af813b02c6085c25d8aa882bf031c87686fb0246057c5618b0302de2aa40b9816f155217fcb8985bf039d05ce270895b050105be2ff821702c71a5c577413b800a048c2ff815f0276058c28880a282c70f6c4c983a32b522d920afc5ff0276048c0638005239614142868147024a1c2cbc64125818e14342df8124828f0014288922c8277031c10c8005027630242ff814709c2057c5fe88e714ce24420afc0c7027630240af814709c217fc091800526a62fe41ab91ca828f1dbc10c81470a61057e09d8c09018e1dbc10c8c012946051e9f08be28277031c05e938f027634ec272950b198504ee09d80c7271e102c0a38ed71a39051e063938f274e330a09dc0c7271e02f40a34123818e0d4c09181ad027643b40af8b1106ea4d1c27084e51a764d4c9a88d2f07f645aa0afc37f000a057c0b1840b131a14040b7957282c70d9c063813b0ede048c1a98163268e139468a93a71975058e1a98b011612063c3729539113620cc9dd8aee82bf0d9c09d812306a6031c0b1817302be2c120b9c76f02e602f49a380d1280213943d68d15008a32ea0b9cb0116122bbca9c80db008a226a0b1c3670276031c091821306fe00140b180b3017a2c1458081810a0218542868aef2e2e5df458183fb1261058e1b3813b018e048c109837f06a600140b18b051602063c0c0850d15de036cb8c804504e6203c44d87cb1006232415188352c6a06f40f687ef2f5d058e063813b0ede048c109816311424f8492a9401196d058e063978f0275057e68893a7196d04ee09180c7197e2c3406781ad04fa084c26493c31a8a1eb41b380451a31048e09180c7180a61146a2835306ca34643b4816302760df465f815f1a72138c265947082bf140c0c3400ba7661d5c281819f26e2102c9d581a30015048e091815f15866114588415f8246031c3b7816302760df41a9800502be61141b28d1d19860e449cf93e11a7602cc297819f09c2102c0b981de82bf048c1a98c0906ce2fe40c6815f180106360918c090dd604ec1bf80050816263428084d702df11e4216412382c604ec1a980c70df617fca448123269e13840b78c0126a60dd20b7c0c706a6048c9a784e102c617fca44813b06fa05bc099927d01660ab465d840b0c66030c0d1878082df0d94063835302464d3c27081630bfe522409d837d02de4cc465d8187a766102c0cf84570eae13640d193ab142a002e00585b308a505be3b78d15172a32cc9d9840b033e033c3ab81a3275646bc11d8d0e82472b0c1b2812282c7031c10c8b0d158661141b28b110247048c577415d8c66074a09dc353018e05745868b0515861dbc30a984506ca2c4458094d706ee1b7c46988c90a3e228c419868b2ce207a410b94a5155204ec15e93870d362bfa0aec15d02c605ba0c0c679131905be04480c682c761141b2816302de34bc6889331196d05be0b1816f0166031c0cf837d000a140c0ef809502e7136423d843482df058c1b29845018e08644738d1d273e330a0b1c365018e346469680d102c602cca0087ad253e5c6465f4163818e61146a28503033e1da4002935b173646bc4c980d482bb031c10c835302ba058cc22816f1a3234b469c8d450dbe065c06887692946138ca44889b27f60a64a34416f818e05bc69786651a5105be30a817311a605bca6b8d3a82e71bfc063416f8c2a031c3b7883911a6535cbc98d1d26ee0a640a34163818e08640ae8353180a30045fc815f87222f8a0aec35306ca0d9c6028c011c7e302209dcaa909562c1a063ccbd0276031c6a08c671a7a2c2c30b80cf12124cc4a1488c91a2e300c94f93d9033a4ae43a68b0e8277319c69e80c71a8217fc3b38b0b02ba345c1b28c03027608449e28cbc82bb319c69e80c71a824cc465e40c7997a2c2cc228c030422319c09d8d3d27864e7c3d68d1710e201a694f86ed00d1025e31e8059012e00b40634155801a3d0a09ed29311a504c6108831a82472c049988ada823722ec3df411993ea1cd2077c5ab15d243f2048c7450fb5)) (q (ReplayFast.packedGroup 6 0x3a54091c0ed087e100c3d592a8822b044c026874d0eae15741c18221004a07f41068114823b044c026874d070608840fe820d0aba1d5c00c945f04de009408ac24b257a0014303950108a23a54063c0b301da031c2018115019e4134762411598ae313c1d08c4882270be4012404f80ce252c4a6804f16cd042e5fa80fd987e4f9c621404da57a036407d801908620134b5f80fd022609bca8a874f06220d32026c0d90862006423f9467000a03ecc42834f259607e40d0826f070601343a7875102160094b6595011c31044e06c96bf01fa09bc085c5532a2a5b2c12c40fb844a001479d40f98c0e0092063c0b3018e03261b18024818f2dbc06392bd16f5031e03380cf01da185c294821930ba542c00287ad24aa138471c929f11422e0415c94a3250609c45bc88b10fe101b6007806700da031c05980c901f22ddc5c382ad0bfe61145dc40f98192031c059800f30de019a064c5111a8601b4002800f16f62e2c5d980c9085a0e5c0188e7b174a61149988bc88193003c5c5861716f6019c1fd9343308a21ac9838bc880db01b4063cd43000a144421b839700620234b56406d9a86003c03380b300da2dec5b780cf00dd01b610e80c30016350c288800f00da13fc0598067018e0864c228b91273e2eaa063c00500ce2e2c5de8bc9174a031c1c8406d843a030c00580b31a860014288800f0bfe01b407d8b8b177a032407c842d0a0a0e8c75a8bc72ffa2eb207dc067055a138c5c440c9881a08740058d43000a003c5c58bbd01f214140648bc7175a16fc2358269246103e6033835306ca0e445d240c99a860014a3c8511043a4fa411d875127b101b600785ff1a86051a007c0ed1a8603245df800f16d214445e280f9179a138c04691c702a201b207cc0ed1a8603245df800f308a2da2063c3532ec20092007cbc5000a019c05e819109ca003c5da80d128ca1f4c0638bcc801f2f14002843900ce02f42728191043225944b384c9179a143c0638e3927061f4c9499329174e1f2c06580cd000e20e4372928926ee22344689509099a21a407d800e8193350c00280c901f2396408584672522102c1d483ab0c89042e6a180c901f22da405984fb178a00140338bb528ca2f341dc802481f302cc0338bc50432030c0f1821d179a002c3b491c11769032627d8d43000a03b40338437008602f45b4912f033e20dcbd340c786aa00945d3868512b102561a992bc811b0db40124067954a01045518067156a064455c8d43000a2adc3b7953921da226c55e88330a1e38e455686e506aa4eec5534089844a2af40a18ab90ece0104551835b00ce2ad4273945511fa233c044406789e62ae455b876f00822a8c49a8005154a023455e84fd00ce2ac4299889b253e38e45569719154d019e0468abd000a39b455d8041154624d455b8ab90e562abc0339716811b2a940208aa3156e43b455c404180820092044c909154d01061b692bd28ea087409f8511106e29040cf804080cf185c553404f80922d7a023c0b3023900966a18024806b00d40898968806b14c444e87cd0432023408a92fe804b013c012810b16e2032406380350a1a022462d83212636052c56d806700ea14c44538219136626dc6238573008e05da044c025009e031c56d810b006a0e14064853111364a7ca5d9417188d019e012804f018e2b6c0648227188d00d601280c715b6013c0648219136626dc3b78089010200d41a98fa500ce311a01ac081004a31b407c80890fe21ac40858b71018e2b6c02780c90a6222743e6889b106608644d989b70246319404a8c5d294e4bfc07a9811006a023204ac02509f62b6c02780c726a64d4404a8c60824717dc2fd8531113a23743e6889b111a21ac98693830dba5c249b18035022602d496895f90c6e235c359887511521decab4845f076e52b2044c02515b603240d68089188d042e25e80250a1a03e40b380c715b6013c06485311142233c44d8833253e26cc4db8c470ae6185c11392b90c7a2f04bc0859900b216f405840f9818e009456d804f019214c445088cf0ede530c62340c9804a042c06498451315032607c810b004a2b6c02780c7144e2574059806f01920572085c025018e1fc468584e518ca00940028775030214344c6865915b6013c06380f92f1a009402785bf0976317a07cc025136626dc56d804f018e2dc406f8c4681b719e46a34089809e185c06382190a62542c113889b2b2257442b4804f0c2e4a7c31e80592572176c1168833005a00940448777018e1dbc3f889b718da3d3c04b93d90fb60d4c3a2408987660dc43f8405b8b72184cacb404f81da0096063804f161a048c0128b9b127e35140d4851108c10096063805b0a1a013c5868cbf004a022410c94052c690226c22827c804b016c28680c70eda013c5868cbf019e08645198a37024600146a284c9235e58d404480d51136228410e929f10d6495492680e900f201d405b80251a5a4e5c9ea80f905320a54190918c804b013c09180c7000a0e8c38d89930a2251e469c80c327d210b432184e326c2009427b873c80b7013c58680c702460ecc3bb8d4527b206a2027c04f15de016c091813b076614340638163009e2aa4b1a88a1119e226c435929f042e0dec30b971502da2c149cb93d52656036cb8c827114c61ccc7778b0080b7048c09d83b30a1a031c0b1804f1552) (q (ReplayFast.packedGroup 6 0x13c081907f00563c02081c1bb04ce051c77d8f7302063b9a0a3c17100fe1b8c56b404f809e003a009c00100161ddc1c181fb145a141413c80410026076401e8e59028e59ec3df811c828f010400591510025007e761813a802700040058777070607ec51681f9008204cc00f858b0d9641bc0098648803f01740208267001609e43bb83830066007c54185ab1cea59ec09981fd03f2051c32f844e828f010409bc247004904ce0198b3a820b00cc24940ab8cfe0092020c00b008202ac282804c81570104005810500b9029e05380aa81eb120c07a4105804e00cc13c806b007a04149fc96c11f46044a07ac485022502ee09f8024811300cc7ec404180663a8a01dc48123f1002e02e80890076002c0208b5301762b52069c36f004902ee8768b5b016f00cc03ec02500d31a1403e404180160174044803b0082185c067806927ce2a42034c05d0112002c020803b016e4b6461e8211274e4f0c6b987ad06ce01a205bc05d0112002c02093e70075010601d803319fe2fcc3b790ed017a4e8c6838b8f0eea24fc1a9934709c2139467c86eb131a11d437784d708165102005c05d011200ecc2280b70082002c0a38d0719fe2e3c3b393a2801700ecc228041043a04cc02580bb19ae341c67f83570bfe086409b934f291233bc2708cf924fa030c00540bb819e01bc6e593311ae5010657d8b5b00824cc4099804b165102de0599845035a0174044803b01a6010405d80b7028e341c67f8a13142e2e3c3b385ff0432449c05f91af1136573408881ef019a20cc3a388b919ae0d5c19b80f52c31051e02e8041019e01b403f8215289a372c3b791ae80832d4c57d8b5b008217fc7e140d38166611402e8089007604cc93e88b909c2034c57d8b5b14962ca2069c0b3043604cc45c927d09c20d4cc22805d011200ec0698d07269e33fa069d3e70b46372a01dcdc716ae340c067803b308a276c8d7800f0dde02cc148403b96ae033c10c803300763104c2d84c90f5a49546e68045114235dc71c84e10a590226c0380891a0600ec6208b570422033c9e187ad008a05b46bb408980ba601c06984b70112051c5c78bf302c6083c05e88e709ea33ba0a3c6171212033c46994290f6a448c5b54089896e0174c0380d315f602240a3816d94ba00920b1cafb17e6447467c40d3844a373409380d302a300f40214147a6622ca403f82152899017606a805d044a03fc25a8779028e27f46b28ce5235a292a0a3c05d096a2cd411280ff01aa30942b78211223a239c6c484f51b0101760a3805d024b5e54012405d828e017433c80ff0cb20544133807301aa00cc0b18513024a242401e88cb11ba523c270912e82c703fc06a835b14f230845f48219289901760a8814704da01341338033000222ec3bb86d70d3a058c242805c82c70094133908f02bf12f49564151828e0544134802f02bb00cc26a4151828e055413c837d02a225dc012415181aa144c064812501fd051e0a39845028e054427080331c7245720a3c0d5166a363c10c80ff0282221c0ae814700e65134672415d966a03542db91d909c2138c6c48ce508ae4cc44588d64828f051c0aac00104dd051e134802f1b1e2cd410c80d50ede051cc22856f133a1064be3804282a3363c59a821901aa1dbc0a3c53127c233920a1c2db004900be1338141006600047be9231223246a402c81432ac60bec17e917d0c0a41ec0b8802f010a1e8c45e8945246a1564887414384ce00cc7be8001223201643fa926f0f4222d44a292352b3624f483d413b806600047be800324624464c3291a8824b03549988d6121da3042069cd07188a35ec9d38b5a8003350c000409f91760b8c2cf40018002027c06483148003000412d80051d45027e002800104b63f62000c09f004e000423f80d282470bbc01241059d362d0c1f18eb123924594147964a813f096c04f806b0225031606280c31ecd027e046825b00d60414131809f04c200f4a6f80012db6350c069800508e20694284966b2e6e246c14991f31ebe47dc836924723f5041612d806b014a0df41bf803d020a082c187875f1ab5041612d806b014a0df4082803d0142072c0d584fb03960284b6d800101a710b447b8004814b0bd4012400184b6034c1308c2f083a000c05298171e3230bc20e82632192029401f8123302e246cb35921510a21f0c2318171000227a2091d81721f104761798024814b605c0698fd91d2a0294445411b990e31ec44780fe820f1ddcb3d811a818f185c9cf8ea1251d02be6648cfd13523382049c10702250136006829c807b0324008c011007a0764025c5111cf500f6008806b1cf611fc089401180d6036472c804d04ce5afc02597c7310a2a342f58249069e4f2c13487550e9a1d5c3788a830706096c0fd831d05aa0ffc2da8e590706088410695831cd2009c04992bd000a0cacbda80af09860f6c06380031fba045414b904f007a0042063c005059a000c7ee81150732211c426884b03ea231c46092bb129e457a057c0272b064af400280b3091a129c0018e27022a04740638c7902466194057411d9d86050208ac1792469013672c8113009a1ddc1c181f903f6158408a96e5145a095c08e96a90aba155a08ec1132796177a08ac673009b044c00c92bd000a02cc07d804d0e9a1bdc2ae8383044204740128607022a09bc039961702aa) (ReplayFast.packedGroup 6 0xcc0778485090611f4051835112b20362081c033086d03be038803d011200cc1e480331ce102260648071816e0174253801f006612ec25c877313b601c4044800f01de040c60a8ad318662fc436f8357029a216c0cb871b186d040e019835b250613a444d889d10661f3407b80bd21e64cf438d8d6c81ef2c9c9df8af881df03bc26480f382d62c9a077cc1515a630aca4f889b253e5c645f8408980e20174044978f1142233c87a85b7113e22149c793e7097212ec253801f001a14545f98bed29620eb4703408980ba007c25d877300e217fcc2084b913b6129c006806701de03cc5638ad5159a2b0436f808881e717fc019835b12c2522438d8b2281df2c844b08aca80e3017425c89db003e12ec3b984a701e603bc0388b5b168e019c5958691029a063c07b8b4106c22bf207bc4b913b62cac019871b15fa43045a7407180ba12e400f84a70976276c07980ef27ce02f403780d119e23364019835500e21c6c67d40f38a5200cc6218b591b72003c6bc80bd06ee0d540c7933b19461c6cbbb8da881df14a400f80d982162b5a06bcac727ce2f9a02ec4b309720172053c36707650176053805d01ae02dc6808b55274e372206bc0d700ba02dc6ba40d7814e0174253803309763cec49a8db51b962f240a680c916aa34040678dc90c2e02f401e8033004a181c6ac83211ce23fbc138981706e648dc0d89056814f017400f8033187e029c79d8c12814f007c5688bef019e30ec30b84a71862017461f943504e6204444284bb09722d9c61e8051029a526c1b984550316065cba08c348143185c1bd87670dbe1b0ca1a405d80ba007c2598ad117de033c61d85ff0ece129c6188033001a12ec25c8b67187a014404486df0dba304c61a803d09f61c6c2198c2907f64f449b440898d22185c1bd80ad0a3e222446480a080bb12cc02e40618422083c033405d80ba12ec49a405d8976009437d805d19fa2d442538db1003e003c0a680611b76328c94e406199fa00cc27d871b1b4229646b8836328cd017e0648b2480bb000400683db00ba08e402f826e80bb0174253806115ee0d6c04480b3168a1a4430b837b0bfe1d9c00684bb00ce029c1528273164a035c46688c9110a147ca4d86dd08aa27045a440d7968a019c0a683a30c2e17fc3b380330c4e16dc7038e5b075a2d240798496814f185c2ff8767100e201444288cb014352c431383ad0b6e381a044c06115ee17fc1ad82ab100a232c484406180ba17fc1ad86fb094e00cc000800d07b602f425d80610556201446580890b6e0fbc1348183211204bc8684089803e00cc000826f011202847e78ee71ff640dc7f0986508b64032050c37d0066000406c8e59007a537cbe387b706ea1d7416d82470e0a0592044c03300023d248019109231a4724013986523750186000800d047209bc1ed805f87e60a3202ec5ff0ece12e400f8cff16a64b649e240238786580401181610d520fe41d283a70aca0c7c2368f668077256497386ed03f212fa015cb6900ce4f9c5b3401f811a007c10e802b011a007c0994015803e02340868015004900ae01d81dc803f0174015803d29be009c1338269004a0db400f402b80560176012803d29be00cc1b68e94805700f4a6f806b004e00cc000826704d200941b6800302763f740ea8297209e3cc487d912b22b657a498b40298032044a00dc00f268e019a00bc4850149004e5aa85ff16a1002e009800b00ba1ddc1be8017003600a46ae959b04d21b5c541825d0b361a842509285097a0722014c01700d6022400b8487001600a43bb80330dae1a7434f801b0b1e4bd402e967b04ba5db42cd40298036005c009837d00161ddc02e826d0d9a26ec48986212c5a246c018401b890a005e009837d00161ddc02e8033003600a401597a70b1a116c13484a908fa11cc1b197950bd22a0c013801701de44b48ff965b0ae23ef40218a35059d00ae00d801300161ddc019802b00be02941ee833d2f2a3a5c0f2405f8052010600085468057006c01380888053004c1be800b003612f401982672c923844030805f06823f6200dc0290056006c009800b0eee1b2c05389ba805300ac014800b02be004c0198fd91c2209943be402b803600640aa80298036004c010c2e90049006e00d826900260df400d8001004200a4a5d826d2272073402e402980260294005802506c6006c1be877700ba00cc1bc8029040e188473e8d5b2d8209b415a96b51e4e1132014c013014a002c00d80250d9a1ddc1be83352f2a00cc014908f1cb23f62014c01b00260df4005826d0042082c0198e47014a1ddc02e86310ab6193cbaa84492de658b4a6585268043004c0528033001600941b1837d0eee00041008203021228b473e87bf068a5ad47ec80a125221c7a00dc01306fa002c3bb805d1506097436b88bb0d3a006c052833f1de6166a00dc02504ce002c3bb86d70d3e097402e82470bd21164005979500260d8c1be897704ba2a0cb3d877700ba00cc00d80d9050a2b3c2f98029082a39d2009c04100160ecc02e84b50eee5f7c13c8505070607e400997a70b1a121413a867f08fa009c239811d0056041c0108285026500ae2c685530f16099c9e598170056035c08180f70542043c7714103a9160d24651807f0bfe3bc408540d78066000482e907d0a760a8411580d7033500ae13380330376)))) (q (q (ReplayFast.packedGroup 6 0xd402e8b6f097a00d402e8b6f011e001c25b8c52800f001c027408f844a001462984d50131017602e808f006a02bc066d2e3004902bec2282250066019c5c68b8b16be02641aa934709c2036a02ec01f00ba00d40578067171a2e2c5c8938f16bd02be02e80af001613040278cfe815f025402e808f0d62001c0858d0115ee33f45f78cc906ae084405e85ff031e1a4c9bd84bb19c212ac2df8cf321ea233446988cb11d21f440f58805135a06f470e82aa812b0884019800125f2055c9ba87c70e9e0e0c1ba82df02b60b6c16e87812ef61d7400d8e6f00c30c246f886bd0015017600f803500ba12dc5c8405d896e019c5c68b5f00c2447405e8b8911ce13d45c3403580ba00d404a8d431a01017604a822518a6025405b822519fe2bdc0b3800100ba2f2c057405d812a017205bc6b1096a03346294095813200d404a815d01321ac40058c588133001c05b804e812b057401a801b18b100d601a80d1006a025435880cc812b350c57b8215011e00d41ab80dd0bfe1d9c00286df19fe038c5f780bd148a239c67b8ceb0e36338404c80950e21038e00f80359a8600d46298125001100d63f8808f1a8603746298359135e26ac01a8ad881bb33f407680d180121ac402340cd80ba002a04cc2150ece1b7c2df807f0c52233446988c911961f1442c87b5106623741f3912301ce52e40f7809911d60cda065d7910049025647e88cf11f623a42df8624811f023c5f3801f1895023e04a8ccd011e335c003805d18950256066808f19ae032c0038cd319b2335457985bf1896025405e813d21e903360478cd70196001c6698cd919aa2bcc2738cd109ea333c30a80d12852312a065c08f19ae08940038cd2813307c40718174811f1ac40238c4a809f002468340478036002a003c04f0012011c3b68c5901322fd405e800717224e8c00d80fe800f011c0048c59009e02645fa80bd1a0a286c50f82192f1e01bc72b889f113a22840f781f1019603340398007110a23a43e688cf095633d4348808f092a12ec06e85bf2e2e26b404983b10c5218442b89593026902660048047003e3162023c0470049018e1b792e703f600147a2831c80b7196c2088704809f00940048afd008f14a400280688013002456c801f15f243b4560400980b6002400f8c568013016c0278769004a0db44f9821b09c2011c004404f804a016c0368529000a049c8d48127003e0db4084860718961b7c1bb821d07061d3caeb89ab135e0864082840900f202642dc85bd2c6a226c41981ad0bee043c386862309f2013c38480630fc2314411e8fd129760af4163825b0676031413f8faa824f0414b1a889b06da1da4093812d0bfe1c24084978d0c0e188c35b87db189504b6b1a88a1119e227446e836d0ed214a400297930c5218ac2df86bd0e8e1c3c27084e3027e20dc91a8a85033e19d43438ce90da6337a093c1052c6a2284467889d11ba1da408786290c561af4bcc410f820a58d444d8833043a0db41c1874f035a17fc4d789ab0212181c625804f294a0af409f85110a31041600f80ec80b7016c5f98bf1020a2fa400d87f0820b1da42df949f1142233c0bd405b804a043c264812709d203b44d7853100b6226c44e883311ba04b46258363097603b462685bf012609b4082412d89d21da436f835922ce49a44b094a70e263d34400410f804a043c096938f16de26bc4d58c4b06b200d2096ca0b141e1d6466a410f86c6181c01e810f024f340c9c78c56821f0424000938f017a0d6c7e38b8d19963fbc17e9496821304245b7410b8ed61d9468240a58432085c033409b87e609a400c82090b0209b408980a502160fac04d98152ff629a4012837d06fe0d8c1b784730df210043538e7c821712d41cb86b100160094085853d0c1e03b42db84bd1ffa5e540289725190e2b9c62980cf10b9042e2e480330412006405280270b02194c2b285ed1785042617b8c48820b4764096978c820712cc07840ef890a03ba078c48500d603be2408005086d024e01281390125028e0768caf19522bb44f38c58812700941ed92bd000a24fc11084ab031203bcaf18093004e11f44048483014624da049c09304d2166a077c22113c60e0c3a88451044206240a98ead23320f6c25583830e9a58ec95385490aaa27e412280ef05b2557432240ef87b6088495e84ab1d5a4a9c12281891e3e44e41d6814523320e0c3a68763127e0bcc32c847f090611d44f9864d1e560f14547834919465e346a78daf11da1afa044c08902250396067938a81b3001472d4089aee6048a038c0e30e6605a407888f4809f07bc0c9819500de03949c54035831e1d9c274803480933c74bc7401b897601c401e801b08fe120c081401b80e200f400d84850902040a00dc4b900ba01c4019895913b603bc044801f0ee600341ed811d057a0364270847d08e214bc44f8823003603e4294804f020a0c2c5f28c0f130626040248ac4820b2fcc56a89a313420124620401b806625644ed87730a5e227c411803d022609a408e82bd00360d6c01286070212041483e810b021e3e741608e7f1f2d043e05e812706162c72085c03323c104167eb81b502e20412084c067001e4f9c5c84105820a3ba42d68eda80373d2482e81710035036604480710066256402e8529007a007c051c0a306a20362077c08900ba14a4038803d003e) (q (ReplayFast.packedGroup 6 0x1b3a016c0ed006a00e40198c8713862b844e3802d01fd00ce076861700662b9cb8b8aea806703b430b80cf2716215c653401d897a00360038005003a0034000801b002a09bc0059617009a05cc019802b064200c458d800f181d00ae033800f005500c630b800b00a20c84018971711aa2c62019c6631cde0324142403180160c8449793e71625003600e8007001a00c4019810300a603b430b80430176011c03f80512e4a2b9a018c053006600c40b8806880af2b9c753805c808f03b46ec85bf1f5e2baa021c08501d90036076807302e600340368403013a033c9c58dd9190d00763588047008609bc07880ab0039014e02b80ec803b1ddc2d8801d0111010e0408073001a279405080530085028600692ad015602263bb88bb0dae1a7405c40438412166a013c3db01423c1c044806500861c2448785450f110096013802480c7018c012403b80760092001c003214500de0018036818b0464012409f813e009205fc2f7004902f615b80248173423c01240b78006425a057c2cb004902b61708024814f0b9c01240a18006429a04ec0032161026612280248113000c85240698006410a032c0032165010e00190b48083000c85f403380063c42018d0ab0007000c0e34017880a14ca001c4830472000c00b402781da001c30b80cf06de18f4406929f024232ba008c2af060d000e0128003047203d401982df05ba00441b680030472026c018826f00021fc482b8473004e11f47e481b72349004611c8003013600c4137800105be0b7404c837d06fe0d8c1b6836f06f202240038011008212cc07680310472010a020c2df008201a2008c2390006026c018826f01120042021d2a91f5e100a008c239013600c41379501000e00043f88a690472026c018826f000208bc11e87e7118e019408a804308fa004475f811a81330b7416f836d0006026c11c803104de0004117823d0fce20b417d8323064a1fc4021c027013611f40218f29036e1e42044c9e30ea6155473e4041803a16c2008d12d1d7e596a001c025002204fc008821d0096000c11c8041011245cc09440418022000c16382390062044c2a38255018a0432008c01100060102047d2e717be5ba2020c06b257a03ba008c0030472044c00c8041004a4af43f880ed0b5e1f9c41f80990062001c15e809d00ca004404786fb0cf20d7c201818f1f5e31cc0958ca6813b03b400380310472059cbef8035012602165708faf190d00460018025257a01940478085002200140768239022600c433f9173080615fc7d792a8808300c411c804081330b1400182390226006495e8031303208e408985470002001c032808f0d0a0212047c0311e9247242478d8a810b03b401882392bba3ebc555406581da00c411c805780ce3ebc5bd400380060b740124003800600fe16f80248007000c01f83db003652fa01fc057007e001411291be807f000c11c8031007e391c48c824080af000c018823902aa1e32018c02500ae04e402b8485053609b402b944f00ca166c9fe803080af003402b405d842a0172038c691029a04c202bc1c7090609b402b81c680db100c95480e501d901a61b1810680bb0dec067867c80af11cc23e8100808b033c30b837b0ece0d6402280eb0f5a1ebc94f88330fb61ccc46e82bb0292015a022c359019e185c1bd876700ea011440a883911fe02b415d8057a1fe1d12022c7d103ee05a497f400f803602f400282110016001c35880cf00ae4f0c3d887ad0f8a4a7c02280d3127e017475482712572035400792ed123a01fc6aa81731c85017607d927e808b011402b800501c201a4ad44045817a015c3ba800b000200140d6895900ba09a40228bdf0e6a4b9c74581fb063a01b42768e71076a1af47398fe080db01ac72c9301023901160d680bd00ae01740028959000e033c10893c30f5a01143ba837b00160df402197c7131a1d740a2873303224bb46b5405d800a1dd406987350dd211aa02bc00b1396001c06780bd04224f0c02e87ad008a054402b405d817a001c06792ed0015015e06780c71ae1013e00380cf0ddd00d625d80350966001c00d8067001e2deca24895512a200141ed98450fe2015c5bc872b07462ddc04e9342806b12cc1ed80070976019c00784b9009e2dec5c0895112aa0294016806d0fe100b6274803506b200b2027c00f00ce001c9f38001001e185c03380cf17922f1c3b385ff00ba52ec5cf869301422e9401e86e1009d01760078bc90bfe185c03380cf000a2eec34880a1174a00f402e80710dc22d9a038c0bd278d01765e485ff0ece019c1b2804fa76e2d9a01ac76f019e0dec2749283005a089c9fd889b031e02e405a807112d100b630b80cf3086089ca8585310bee00b444d929f1d8a0ae402c92db2c5e0212004d2b928324ef2003c00702da00d2003c035019200d4012805d011e0444003804f001212e400486b10ed2002c6268b6f017e2b62047c32b000e013c004805d0d621da433f84b90226002c626826716de2b6403f80bf274621047a4405d800e013cbef8008809f00d402786b1014e011c62c404f8132001e01a8af719fa314c003836506ce2fbc6808211017a44744738cf7283a33aa003c05d006a00f46298af7000a013c5f780bd20060d6c003405d98a600d467e80050bfe001e05b8f3b000d013e01a80bb0095001e0038d00806b) (ReplayFast.packedGroup 5 0x2661088d51875000e000825b000e03b430b8003002200d40b3800915ce2bac201876f014a52ec07c806315c62b7c5768691002d002601a800304ce0024076978f113621ac44f8885009208b406f838913d652b4a5889cd00462742004c003194e27644ee8035019e059c0768617026e099c00481ad308a32a401292a918e63d0c03c8075006631f402586050b3900ce34980ed0ed6085436f87db10ca1eb40ca81930f0603a2012c0cb0e9e023404c8953017a575c05680c30a5500260768ca70ed600d410a80cf0c2e001400480d300c600ec6398ea718fa052c095886506660dca004c7f101da329c3b58035042a033c0b3861706f632a40048021255231cc0a58693063631f4081803d17ba13ec64e86dd22690086076876b297603e464c807118f9002665487f101da1dac4ee8215019e185c002814301923a9c63e86df001201144328271087e016c6394011800e03b430b825b04ce00340088ae715d62b840499717003b023401c87f08023059c00380ed0c2e096c13380cf00221dbc10c978f301601249c5869700de226c11685db0ad24a7c419863d0b32016400e89c70161007600380ed0c2e4a7c31e8059106608b406680930b7e028c1a980c913d6320404b80908023033c06680ed0c2e099c6438ca71952024c4e59715101a02340a180c911921fc497c8c7d106600e463994a700220022006c0ed0c2e130ca5d8403001a2dec5ba8b7f014a5c5a006c0ed003a321c4e1800c803b085403f8032800712f425c80ed00062dd464389c315c200364e380de800704943f88039010203b430b837b0006019c4aa895116f62e04067876f2ce2012434b84e9271601bc44d85db00f602d494f88330c7a025c43081450b062dcc182814f294e4a2a001c08101da185c001807f023e2b9c3b39633113e226c4508885001a233c04f8add24ce01fc1f0938909522b8a001c1250fe200e404080ed0c2e099c1bd8f4300062b9c576876f2c661a5c44f889b0f8a00347a4809f2bba1c0456e803d0a3e052c181817502223bb2006c7770042032436b811715bd000e1338f43024a1fc401c808101da185c1bd80cf249a4e2c3d687b519524a7c46987670c7a530c0018f49013e1c0463983030a3d000e09280210192097445d8c7100ad0006002800d02ce088401a801d000200540aa804d02fe00943e38ea91cde0184060803f00060bf4191882910325eac23a80b6804b061400a804d0192048c75480af00a9007600e8007001a059c01a80cd01da185c01b826f0086092c02380a30126499c046802511a61fc457388a3007259c201bc167006a0334039808b010e00b43f8808d006e))) (q (ReplayFast.packedGroup 4 0x74049401781da2b9c30b85b714b5004607685b7024a1fc401c9724801b001c0768617000209a400c80050136391c13685b7019e60244ee8ca90ece0044653800d006a2dec0218093101a5c541a9808d019223243f88ea718fa20cc3ed802d00ee1d12006c0ed000216dc0038617301232a40088ca7019e09a400c80050136098c136837b02ce003400b8113004e01ac954802113261fc200bc21501da1d9c04680c90fe23a9c010890718e500460768767000216dc00386173012277406782690032001404d8e4704da174413c812500860d4c06487f10c5a249c63e8ea700722324926929f10661f6c03b87450c79000e069808d0192004461f4001800e0004133825b0006006c00f800b0d62005c01180cd005e024c0a180c907be4be40418033004a03cc5694025804a084c9988ac6806700145a88013164a16fc76a40238036002c358801f098600aca5d80510046009458d832100662d6406980be8067007c569835b2506461444d80c9106603da012c00b000a185cb8b807d005d008e0058b3116322d4419085bf234d005e001801b00161ac400f80010132096c1338007001e002401580cd139600bc07e80930286032405383df25f258240ac801127ce013c9a480b3015100467188c3a8013033c007800b00124f9c3b691af01a9) (q (ReplayFast.packedGroup 3 0x16dc00380150036002c35897fb000600240078067002e03240098b2716b205ac5694017844200a4035817d1a6a3aa2009c6b10022032404a8083266243b406b400f8036002c3588269002a16dc003816709864e6c0078b5915a62c6c27482fe801f085c0b3800b000a185cb8b803102820192004c00516a22d540098ad106b64cc402f80408007002c4e586b1000e003c004802b0006602c02780d50166527c049889b06a603244198c1528e2036461b400380161ac4001809318410036002800104d20064131800d0023034c3ba808f12b20312006c00701da185c000826d0b6e00345738011002e019c01a8ae12e4a) (ReplayFast.packedGroup 0 0xd43001a001400082690032098c008826d0136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35984 : (runProg 6 (evenMask 217) (s35984,get4 s35984 0) p35984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4717 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6321 := (m.poolC false [20, 39] [30] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h84 h86 h88 h92 h96 h102 h104 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z6989,(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z4338 u87 87),(R (R Z7778 u40 40) u104 104),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R Z5110 u26 26),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),Z6068,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z162 u20 20),Z3716,Z7173,(R Z162 u20 20)⟩,⟨Z1048,Z4696,Z1048,Z1048⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5361 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3008 106),(R Z6488 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7332 u92 92),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z4814 u26 26) u72 72),Z1349,Z1349⟩,⟨(R u102 Z2382 102),(R Z5505 u87 87),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3186,Z6746,Z3186,Z3186⟩⟩,⟨⟨Z602,Z4137,Z7620,Z602⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z4951 u86 86),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2570 113),Z5766,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z6871,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,(R (R Z7016 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4368 u87 87),Z7816,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u102 Z1959 102),Z5153,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6164,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z7216,(R u65 Z225 65)⟩,⟨Z1096,Z4732,Z1096,Z1096⟩,⟨Z2235,(R Z5410 u86 86),Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R (R Z6576 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z3993 u26 26) u72 72),Z7413,(R (R Z485 u26 26) u42 42)⟩,⟨Z1404,(R Z4841 u72 72),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5546 u26 26),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z6769,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),Z4181,(R Z7663 u92 92),(R u79 Z656 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z4992,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),(R Z5832 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3603,Z7045,(R u65 Z62 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4432,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2002 u40 40),(R Z5190 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),Z6260,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3813,Z7247,(R Z272 u38 38)⟩,⟨(R Z1259 u26 26),(R (R Z4753 u72 72) u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2288 108),(R (R Z5429 u26 26) u87 87),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3093,(R (R Z6651 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z505 106),(R Z4044 u72 72),(R (R Z7446 u40 40) u104 104),(R u106 Z505 106)⟩,⟨Z1481,(R Z4882 u72 72),Z1481,Z1481⟩,⟨(R u49 Z2516 49),(R Z5583 u26 26),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3234 63),(R Z6818 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R Z4268 u86 86),Z7702,Z694⟩,⟨Z1791,Z5049,Z1791,Z1791⟩,⟨Z2668,(R Z5866 u120 120),Z2668,Z2668⟩,⟨Z3418,Z6917,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7128,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4510,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2108 u42 42),(R (R Z5332 u26 26) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2987 u26 26),Z6348,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3849,Z7279,(R (R Z349 u72 72) u87 87)⟩,⟨Z1322,(R (R Z4789 u72 72) u86 86),Z1322,Z1322⟩,⟨Z2348,(R Z5469 u87 87),Z2348,Z2348⟩,⟨(R u63 Z3136 63),Z6725,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4104,Z7476,(R u79 Z556 79)⟩,⟨(R Z1525 u26 26),(R Z4907 u26 26),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2537 113),Z5668,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6847,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z720,(R (R Z4301 u86 86) u120 120),Z7739,Z720⟩,⟨Z1828,(R Z5087 u86 86),Z1828,Z1828⟩,⟨(R u49 Z2719 49),Z5980,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z6944,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R (R Z6994 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),(R Z4356 u87 87),Z7791,(R u79 Z753 79)⟩,⟨Z1897,(R Z5114 u26 26),Z1897,Z1897⟩,⟨(R u102 Z2787 102),Z6088,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u84 Z177 84),Z3722,Z7186,(R u84 Z177 84)⟩,⟨(R (R Z1072 u86 86) u87 87),Z4706,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2182 106),(R (R Z5379 u86 86) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3013,(R (R Z6508 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z449 65),Z3883,Z7351,(R u65 Z449 65)⟩,⟨Z1357,(R (R Z4821 u26 26) u72 72),Z1357,Z1357⟩,⟨(R u106 Z2386 106),(R Z5509 u26 26),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3195,Z6753,Z3195,Z3195⟩⟩,⟨⟨(R Z612 u92 92),Z4144,(R Z7639 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4961 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),Z5781,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,Z6879,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R (R Z7021 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4384 u26 26),(R (R Z7822 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1969 102),Z5168,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6188 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7230 u92 92),(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),(R (R Z4737 u26 26) u72 72),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5414 u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,(R Z3998 u72 72),(R Z7424 u92 92),Z491⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),(R Z4847 u72 72),(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,⟨Z2454,(R Z5561 u26 26),Z2454,Z2454⟩,⟨Z3219,Z6780,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z660 79),Z4188,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u79 Z660 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5000,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2624 113),(R Z5836 u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z6904,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7066,(R u65 Z66 65)⟩,⟨(R Z915 u86 86),(R Z4460 u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2022,(R (R Z5314 u86 86) u87 87),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6280,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3826,Z7255,Z300⟩,⟨Z1265,(R Z4758 u72 72),Z1265,Z1265⟩,⟨Z2303,(R Z5439 u87 87),Z2303,Z2303⟩,⟨Z3099,Z6672,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),(R Z4048 u72 72),Z7452,(R u15 Z517 15)⟩,⟨(R Z1494 u95 95),(R Z4894 u72 72),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),Z5613,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),(R (R Z6832 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z703,(R Z4276 u86 86),(R (R Z7715 u40 40) u104 104),Z703⟩,⟨Z1799,Z5053,Z1799,Z1799⟩,⟨(R u84 Z2682 84),(R Z5870 u120 120),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3439,Z6922,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7133,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4576,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u106 Z2116 106),(R (R (R Z5337 u26 26) u86 86) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6416,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3860,Z7288,(R (R Z377 u24 24) u40 40)⟩,⟨Z1332,(R (R (R Z4796 u72 72) u86 86) u120 120),Z1332,Z1332⟩,⟨Z2364,(R Z5483 u87 87),Z2364,Z2364⟩,⟨(R u127 Z3152 127),Z6730,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R Z4112 u120 120),(R Z7567 u92 92),Z567⟩,⟨Z1532,(R Z4918 u120 120),Z1532,Z1532⟩,⟨(R u49 Z2542 49),(R Z5684 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6854,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4306 u86 86),(R (R Z7748 u40 40) u104 104),(R u15 Z726 15)⟩,⟨(R u108 Z1846 108),(R Z5092 u87 87),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2733 113),Z6000,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,(R (R Z6964 u40 40) u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R (R Z7002 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z4360 u87 87) u120 120),(R (R Z7799 u40 40) u104 104),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),Z5128,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2808 63),Z6107,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z189 u72 72),Z3742,Z7192,(R Z189 u72 72)⟩,⟨Z1082,Z4716,Z1082,Z1082⟩,⟨Z2204,(R Z5393 u86 86),Z2204,Z2204⟩,⟨(R u63 Z3024 63),(R (R Z6541 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z3911 u86 86),(R (R Z7363 u40 40) u104 104),Z459⟩,⟨Z1382,(R (R Z4825 u26 26) u72 72),Z1382,Z1382⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5524 u26 26),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3199,(R (R Z6757 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),Z4166,(R Z7643 u92 92),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4965 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z5785,Z2594,Z2594⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3587,Z7031,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4408 u26 26),(R (R Z7830 u40 40) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5179,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2912,(R (R Z6208 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z244,Z3773,(R Z7235 u92 92),Z244⟩,⟨Z1145,(R Z4743 u72 72),Z1145,Z1145⟩,⟨(R u108 Z2277 108),(R (R Z5418 u26 26) u87 87),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3071,(R (R Z6632 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z497,(R Z4012 u72 72),Z7434,Z497⟩,⟨Z1464,(R Z4864 u72 72),Z1464,Z1464⟩,⟨(R Z2478 u40 40),(R Z5573 u26 26),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3223,(R (R Z6786 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨Z677,(R (R Z4256 u86 86) u87 87),(R Z7687 u92 92),Z677⟩,⟨Z1773,Z5020,Z1773,Z1773⟩,⟨(R u113 Z2635 113),(R Z5857 u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,Z6908,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7097,(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z4482,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2028 u104 104),(R (R Z5321 u86 86) u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z6312,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,Z7263,(R u15 Z309 15)⟩,⟨Z1282,(R Z4764 u72 72),Z1282,Z1282⟩,⟨Z2321,(R Z5449 u87 87),Z2321,Z2321⟩,⟨(R u108 Z3109 108),Z6714,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4057 u86 86),Z7459,(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),(R (R Z4898 u72 72) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2529 113),(R Z5640 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),Z6837,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,(R Z4291 u86 86),Z7727,Z709⟩,⟨Z1812,(R (R Z5073 u86 86) u87 87),Z1812,Z1812⟩,⟨(R u84 Z2693 84),Z5956,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3456,Z6931,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3686,Z7142,Z139⟩,⟨Z1023,Z4588,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5346 u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z2997 106),Z6448,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z7294,(R u1 Z408 1)⟩,⟨(R Z1336 u92 92),(R (R Z4800 u72 72) u87 87),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5487 u87 87),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z6737,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R Z4125 u86 86),Z7594,Z579⟩,⟨(R u96 Z1542 96),(R (R Z4938 u26 26) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2546 49),(R Z5702 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z6859,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4312 u86 86),(R (R Z7753 u40 40) u104 104),(R u15 Z735 15)⟩,⟨(R u108 Z1853 108),(R (R Z5099 u87 87) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2745 113),Z6024,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,(R Z6972 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,Z7010,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4364 u87 87),Z7804,(R u15 Z767 15)⟩,⟨Z1923,Z5137,Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6132,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,Z7198,(R u1 Z201 1)⟩,⟨Z1086,(R Z4724 u120 120),Z1086,Z1086⟩,⟨(R u108 Z2217 108),(R Z5404 u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3036 63),Z6556,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z3986 u72 72) u86 86),(R (R Z7381 u40 40) u104 104),(R Z481 u42 42)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4834 u72 72),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5529 u26 26) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,Z6762,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),Z4174,(R Z7649 u92 92),(R u79 Z645 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z4975 u26 26),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),Z5824,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z7035,(R u1 Z42 1)⟩,⟨Z864,(R (R Z4412 u26 26) u120 120),Z864,Z864⟩,⟨Z1977,Z5185,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6244,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z3797,(R (R Z7241 u40 40) u104 104),Z258⟩,⟨(R Z1153 u24 24),(R (R Z4748 u72 72) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5425 u26 26) u87 87),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3082,(R (R Z6643 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z501 106),(R Z4034 u72 72),Z7441,(R u106 Z501 106)⟩,⟨Z1471,(R Z4878 u72 72),Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R (R Z5578 u26 26) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,Z6809,Z3227,Z3227⟩⟩,⟨⟨Z690,(R (R Z4260 u26 26) u86 86),Z7694,Z690⟩,⟨Z1786,Z5035,Z1786,Z1786⟩,⟨Z2652,(R Z5861 u120 120),Z2652,Z2652⟩,⟨Z3412,Z6913,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7114 u92 92),(R u1 Z91 1)⟩,⟨(R Z969 u87 87),Z4500,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2099,(R (R Z5326 u86 86) u87 87),Z2099,Z2099⟩,⟨Z2965,(R (R Z6324 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),Z3843,(R (R Z7274 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1287,(R (R (R Z4784 u72 72) u86 86) u87 87),Z1287,Z1287⟩,⟨Z2343,(R Z5453 u87 87),Z2343,Z2343⟩,⟨Z3124,Z6720,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z545 79),(R Z4062 u87 87),(R (R Z7470 u40 40) u104 104),(R u79 Z545 79)⟩,⟨Z1510,(R (R Z4902 u72 72) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z5649,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z6842,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R Z4297 u86 86),Z7732,Z715⟩,⟨Z1817,(R Z5083 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z5967,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z6936,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z152,Z3701,(R (R Z7155 u40 40) u104 104),Z152⟩,⟨Z1038,Z4676,Z1038,Z1038⟩,⟨(R u106 Z2170 106),(R Z5351 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),(R Z6464 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,Z7298,(R u1 Z424 1)⟩,⟨(R Z1340 u92 92),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2378,(R Z5501 u87 87),Z2378,Z2378⟩,⟨Z3175,(R (R Z6741 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),(R Z4130 u87 87),(R (R Z7614 u40 40) u104 104),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4947 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5706 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z6865 u40 40) u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4320 u87 87),Z7767,(R u79 Z742 79)⟩,⟨(R Z1867 u104 104),(R Z5103 u26 26),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2757,Z6052,Z2757,Z2757⟩,⟨Z3517,(R Z6979 u92 92),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z6990,(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R Z4346 u87 87),(R (R Z7779 u40 40) u104 104),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),(R Z5111 u26 26),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2775,(R (R Z6075 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z164 u20 20),Z3718,Z7177,(R Z164 u20 20)⟩,⟨Z1049,(R Z4698 u120 120),Z1049,Z1049⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5374 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3009,(R Z6492 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u65 Z441 65)⟩,⟨Z1350,(R (R Z4816 u26 26) u72 72),Z1350,Z1350⟩,⟨(R u102 Z2383 102),(R (R Z5506 u87 87) u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3188,Z6748,Z3188,Z3188⟩⟩,⟨⟨(R u108 Z604 108),Z4139,(R Z7633 u92 92),(R u108 Z604 108)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R Z4952 u26 26) u87 87),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2571 113),(R Z5776 u120 120),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3321,Z6872,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R (R Z7018 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),(R Z4370 u26 26),(R (R Z7819 u40 40) u104 104),(R u79 Z791 79)⟩,⟨(R u102 Z1960 102),(R Z5154 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2860,Z6168,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7220 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R Z1097 u24 24),(R Z4733 u72 72),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2241,(R Z5411 u86 86),Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6580,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z486,(R (R Z3994 u26 26) u72 72),Z7414,Z486⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R Z4844 u72 72),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5547 u26 26),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3216,(R (R Z6772 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),Z4183,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u79 Z657 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z4994,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2621 113),Z5833,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,Z6899,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7046 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z889 u26 26),Z4448,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2015,(R Z5191 u120 120),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R Z6267 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3814,(R (R Z7250 u40 40) u104 104),(R u102 Z282 102)⟩,⟨(R Z1260 u26 26),(R (R Z4754 u26 26) u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2293 108),(R (R Z5430 u26 26) u87 87),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3094 u44 44),(R (R Z6652 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z506,(R Z4045 u72 72),Z7449,Z506⟩,⟨Z1482,(R Z4889 u72 72),Z1482,Z1482⟩,⟨(R u49 Z2517 49),(R (R Z5584 u26 26) u120 120),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3236 63),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z695,(R Z4273 u86 86),(R (R Z7705 u40 40) u104 104),Z695⟩,⟨Z1796,Z5050,Z1796,Z1796⟩,⟨(R Z2669 u20 20),(R Z5867 u120 120),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3420,Z6919,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7129,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4512,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2110 106),(R (R Z5334 u26 26) u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6404 u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z354,Z3854,Z7280,Z354⟩,⟨Z1323,(R (R Z4793 u72 72) u86 86),Z1323,Z1323⟩,⟨Z2351,(R (R Z5470 u87 87) u120 120),Z2351,Z2351⟩,⟨(R u63 Z3137 63),Z6727,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4108,Z7484,(R u79 Z557 79)⟩,⟨(R u96 Z1527 96),Z4909,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2538 113),(R Z5669 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,(R (R Z6849 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z721,(R (R Z4302 u86 86) u120 120),Z7740,Z721⟩,⟨Z1834,(R (R Z5088 u26 26) u87 87),Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R Z5984 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,Z6945,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3533,Z6998,(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4357 u87 87) u120 120),Z7794,(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1899 102),Z5121,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),Z6096,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u84 Z181 84),Z3724,Z7187,(R u84 Z181 84)⟩,⟨(R Z1074 u86 86),Z4708,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2187 106),(R Z5380 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z3884,Z7353,(R u65 Z450 65)⟩,⟨Z1364,(R (R Z4822 u26 26) u72 72),Z1364,Z1364⟩,⟨(R u106 Z2387 106),(R Z5517 u26 26),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3196,Z6754,Z3196,Z3196⟩⟩,⟨⟨Z618,Z4150,(R Z7640 u92 92),Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4962 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),Z5782,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,Z6880,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7023,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4402 u26 26),(R (R Z7827 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1970 102),(R Z5169 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6196,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R (R (R Z7231 u40 40) u92 92) u104 104),(R u65 Z237 65)⟩,⟨(R Z1102 u24 24),(R Z4738 u72 72),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5415 u86 86) u120 120),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6603 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4000 u72 72),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u106 Z492 106)⟩,⟨Z1447,(R Z4848 u72 72),Z1447,Z1447⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5562 u26 26),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3220,Z6782,Z3220,Z3220⟩⟩,⟨⟨Z669,(R (R Z4253 u86 86) u87 87),(R (R (R Z7672 u40 40) u92 92) u104 104),Z669⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5001,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2632 113),Z5837,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R Z6905 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7072,(R u65 Z67 65)⟩,⟨Z917,Z4466,Z917,Z917⟩,⟨(R Z2024 u104 104),(R (R Z5315 u86 86) u87 87),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z6288,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3827,Z7256,(R u15 Z302 15)⟩,⟨Z1267,(R Z4760 u72 72),Z1267,Z1267⟩,⟨Z2304,(R (R Z5440 u87 87) u120 120),Z2304,Z2304⟩,⟨(R u108 Z3100 108),Z6700,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4049,(R (R Z7454 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),(R (R Z4895 u72 72) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2526 113),(R Z5614 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),Z6833,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z705,(R Z4282 u86 86),(R (R Z7716 u40 40) u104 104),Z705⟩,⟨Z1808,(R Z5054 u120 120),Z1808,Z1808⟩,⟨(R u84 Z2683 84),Z5871,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3451,(R (R Z6925 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7134,(R u65 Z128 65)⟩,⟨(R u84 Z1012 84),(R Z4577 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2121,(R (R Z5338 u26 26) u86 86),Z2121,Z2121⟩,⟨Z2992,(R (R Z6423 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3861,Z7290,(R (R Z378 u24 24) u40 40)⟩,⟨Z1333,(R (R Z4797 u72 72) u86 86),Z1333,Z1333⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5484 u87 87),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3153 127),Z6731,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z568,Z4117,(R (R (R Z7571 u40 40) u92 92) u104 104),Z568⟩,⟨Z1533,Z4919,Z1533,Z1533⟩,⟨(R u49 Z2543 49),Z5698,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z6855,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4307 u86 86),(R (R Z7750 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1847,(R Z5094 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2739 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3496,Z6968,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7006,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4361 u87 87),(R (R Z7800 u40 40) u104 104),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),Z5134,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),Z6108,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z194,Z3745,Z7193,Z194⟩,⟨Z1083,Z4717,Z1083,Z1083⟩,⟨(R Z2211 u44 44),(R (R Z5394 u86 86) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z6543 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z460,(R Z3976 u72 72),(R (R Z7370 u40 40) u104 104),Z460⟩,⟨Z1383,(R Z4828 u72 72),Z1383,Z1383⟩,⟨(R u106 Z2393 106),(R Z5526 u26 26),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3200,Z6758,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z630 15),Z4168,(R Z7644 u92 92),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4966 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),(R Z5786 u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3331,Z6885,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7032,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4409 u26 26) u120 120),(R (R Z7831 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5180 u120 120),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2914 49),Z6212,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z247,Z3774,(R Z7236 u92 92),Z247⟩,⟨Z1148,(R Z4745 u72 72),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5419 u26 26) u87 87),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3073,(R (R Z6637 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z498 106),(R Z4018 u72 72),Z7435,(R u106 Z498 106)⟩,⟨Z1465,(R (R Z4865 u72 72) u120 120),Z1465,Z1465⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5574 u26 26) u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3224,Z6790,Z3224,Z3224⟩⟩,⟨⟨Z682,(R (R Z4257 u26 26) u86 86),Z7688,Z682⟩,⟨Z1774,Z5032,Z1774,Z1774⟩,⟨(R u113 Z2636 113),Z5858,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z6909,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R (R Z7100 u40 40) u104 104),Z87⟩,⟨(R Z941 u20 20),Z4494,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2029,(R (R Z5323 u86 86) u87 87),Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6316,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3831,Z7264,(R u15 Z314 15)⟩,⟨Z1283,(R (R Z4765 u72 72) u120 120),Z1283,Z1283⟩,⟨Z2329,(R Z5450 u87 87),Z2329,Z2329⟩,⟨(R u108 Z3111 108),Z6715,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4058 u86 86),Z7460,(R u79 Z539 79)⟩,⟨Z1500,(R Z4899 u72 72),Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z5643,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),Z6839,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,(R Z4292 u86 86),Z7728,Z711⟩,⟨Z1813,(R (R Z5074 u26 26) u86 86),Z1813,Z1813⟩,⟨(R Z2694 u120 120),Z5959,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3458,Z6933,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3688,(R (R Z7145 u40 40) u104 104),Z141⟩,⟨Z1025,Z4636,Z1025,Z1025⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5348 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2998,(R Z6452 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R Z7295 u92 92),(R u1 Z411 1)⟩,⟨(R Z1337 u92 92),(R (R Z4801 u72 72) u87 87),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u106 Z2375 106),(R Z5495 u87 87),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3164 127),Z6738,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z582,(R Z4126 u86 86),(R (R Z7598 u40 40) u104 104),Z582⟩,⟨Z1545,(R Z4939 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2547 49),Z5703,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z6861,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4314 u26 26) u87 87),Z7757,(R u15 Z738 15)⟩,⟨(R u108 Z1858 108),(R Z5100 u87 87),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2750,Z6028,Z2750,Z2750⟩,⟨Z3503,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,Z7012,(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R Z4365 u87 87),Z7807,(R u79 Z785 79)⟩,⟨(R u102 Z1956 102),Z5149,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),Z6136,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3758,Z7199,(R u1 Z211 1)⟩,⟨Z1093,(R Z4726 u120 120),Z1093,Z1093⟩,⟨(R u108 Z2218 108),(R (R Z5405 u86 86) u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3037 63),Z6564,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z3988 u72 72) u86 86),(R (R Z7382 u40 40) u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z4835 u72 72) u120 120),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5530 u26 26),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,Z6763,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z646 79),Z4176,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z4976 u26 26) u120 120),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2606 49),Z5828,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3352,(R (R Z6894 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z7036,(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4418 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1989,(R Z5187 u120 120),Z1989,Z1989⟩,⟨(R u49 Z2926 49),(R Z6248 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z259,Z3799,Z7244,Z259⟩,⟨(R Z1154 u24 24),(R Z4749 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5426 u26 26) u87 87),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3084,(R (R Z6644 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z502,(R Z4036 u72 72),Z7442,Z502⟩,⟨Z1473,(R Z4879 u72 72),Z1473,Z1473⟩,⟨(R u49 Z2511 49),(R Z5580 u26 26),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,(R (R Z6811 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨Z691,(R Z4262 u86 86),Z7695,Z691⟩,⟨Z1787,Z5043,Z1787,Z1787⟩,⟨Z2653,(R Z5863 u120 120),Z2653,Z2653⟩,⟨Z3413,Z6914,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,Z7118,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4502 u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2104 u42 42),(R (R Z5327 u26 26) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,Z6328,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),Z3845,(R (R Z7275 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1319,(R (R (R Z4785 u26 26) u72 72) u86 86),Z1319,Z1319⟩,⟨Z2344,(R Z5465 u87 87),Z2344,Z2344⟩,⟨(R u63 Z3125 63),Z6721,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4064 u87 87),(R (R Z7471 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1520,(R Z4903 u72 72),Z1520,Z1520⟩,⟨(R u113 Z2534 113),(R Z5650 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6844,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,(R Z4298 u86 86),(R (R Z7734 u40 40) u104 104),Z717⟩,⟨Z1818,(R Z5084 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2707 49),Z5968,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z6937,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z154,Z3703,(R (R Z7156 u40 40) u104 104),Z154⟩,⟨Z1044,Z4680,Z1044,Z1044⟩,⟨(R u106 Z2171 106),(R Z5353 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3004,(R (R (R Z6467 u40 40) u92 92) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R (R Z7300 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z4811 u72 72) u87 87),Z1341,Z1341⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5502 u87 87),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3177,Z6742,Z3177,Z3177⟩⟩,⟨⟨Z593,(R Z4132 u87 87),(R (R Z7615 u40 40) u104 104),Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4948 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z5707,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R (R Z6866 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4322 u87 87),Z7768,(R u79 Z743 79)⟩,⟨Z1871,(R Z5105 u26 26),Z1871,Z1871⟩,⟨Z2764,(R Z6056 u92 92),Z2764,Z2764⟩,⟨Z3519,(R Z6980 u92 92),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,Z6991,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4352 u87 87),(R (R Z7780 u40 40) u104 104),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),(R (R Z5112 u26 26) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z6076 u40 40) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z165 u20 20),Z3719,(R (R Z7181 u40 40) u104 104),(R Z165 u20 20)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4700 u120 120),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5376 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3010 106),Z6500,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7343,(R u65 Z446 65)⟩,⟨Z1355,(R (R Z4818 u26 26) u72 72),Z1355,Z1355⟩,⟨Z2384,(R (R Z5507 u87 87) u120 120),Z2384,Z2384⟩,⟨Z3191,Z6749,Z3191,Z3191⟩⟩,⟨⟨(R u108 Z606 108),Z4140,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u108 Z606 108)⟩,⟨Z1659,(R Z4956 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z5779,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,Z6873,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7019 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4374 u26 26),(R (R Z7820 u40 40) u104 104),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u102 Z1967 102),Z5155,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2880 u40 40),Z6172,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7227 u92 92),(R u65 Z227 65)⟩,⟨(R Z1098 u24 24),(R (R Z4735 u72 72) u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5412 u86 86) u120 120),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z488,(R (R Z3995 u26 26) u72 72),(R (R Z7416 u40 40) u104 104),Z488⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),(R Z4845 u72 72),(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5548 u26 26) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,Z6773,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),Z4184,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u79 Z658 79)⟩,⟨(R u102 Z1750 102),Z4998,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2622 113),Z5834,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,Z6901,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7049,(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z4452,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2016,Z5192,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3817,Z7253,(R u102 Z291 102)⟩,⟨Z1262,(R Z4755 u72 72),Z1262,Z1262⟩,⟨Z2295,(R Z5433 u87 87),Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6660,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,(R Z4046 u72 72),Z7450,Z512⟩,⟨Z1490,(R Z4890 u72 72),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R (R Z5585 u26 26) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6829,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R Z4274 u86 86),(R (R Z7712 u40 40) u104 104),Z697⟩,⟨Z1797,(R Z5051 u120 120),Z1797,Z1797⟩,⟨(R Z2670 u20 20),Z5868,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3434,(R Z6920 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R (R Z7130 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z1006 84),Z4568,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2112 106),(R (R Z5335 u26 26) u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6408,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z3858,Z7281,(R Z374 u24 24)⟩,⟨Z1324,(R (R Z4794 u72 72) u86 86),Z1324,Z1324⟩,⟨Z2352,(R Z5471 u87 87),Z2352,Z2352⟩,⟨(R u63 Z3140 63),Z6728,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z562,(R Z4109 u120 120),Z7486,Z562⟩,⟨(R u96 Z1529 96),Z4916,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2540 113),Z5670,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6850,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z722,(R (R Z4303 u86 86) u120 120),(R (R Z7741 u40 40) u104 104),Z722⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5089 u87 87),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),Z5992,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,Z6960,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,Z6999,(R u1 Z12 1)⟩,⟨Z758,(R (R Z4358 u87 87) u120 120),Z7795,Z758⟩,⟨(R u102 Z1900 102),Z5123,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6100,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z3733,(R Z7190 u92 92),(R u84 Z183 84)⟩,⟨(R Z1075 u87 87),(R Z4710 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2189,(R Z5381 u86 86),Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z6536,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R (R Z7355 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1366,(R (R (R Z4823 u26 26) u72 72) u120 120),Z1366,Z1366⟩,⟨(R u102 Z2389 102),(R (R Z5518 u26 26) u120 120),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3197,Z6755,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z619 15),Z4152,(R Z7641 u92 92),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4963 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),(R Z5783 u120 120),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3326,Z6881,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,Z7024,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4404 u26 26),(R (R Z7828 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5170,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6200,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R Z7232 u92 92),(R u65 Z238 65)⟩,⟨Z1141,(R Z4739 u72 72),Z1141,Z1141⟩,⟨(R u108 Z2273 108),(R (R Z5416 u86 86) u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3063 127),(R (R Z6604 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4002 u72 72),(R Z7432 u92 92),(R u106 Z495 106)⟩,⟨Z1452,(R Z4860 u72 72),Z1452,Z1452⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5563 u26 26) u120 120),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3221,Z6783,Z3221,Z3221⟩⟩,⟨⟨Z671,(R (R Z4254 u86 86) u87 87),(R Z7683 u92 92),Z671⟩,⟨Z1765,Z5017,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z5853,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,Z6906,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7073,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z4468,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2025 u104 104),(R (R Z5317 u86 86) u87 87),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),Z6292,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3828,(R (R Z7258 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1268,(R Z4762 u72 72),Z1268,Z1268⟩,⟨Z2318,(R Z5444 u87 87),Z2318,Z2318⟩,⟨(R u108 Z3105 108),Z6712,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4051,Z7455,(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),(R Z4896 u72 72),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2527 113),Z5628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),Z6835,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,(R Z4283 u86 86),(R (R Z7717 u40 40) u104 104),Z706⟩,⟨Z1809,(R Z5055 u120 120),Z1809,Z1809⟩,⟨(R u84 Z2688 84),(R Z5872 u120 120),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3452,Z6929,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,Z7135,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4579 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2125,(R (R Z5339 u26 26) u86 86),Z2125,Z2125⟩,⟨(R u106 Z2994 106),Z6428,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3863,Z7291,(R (R Z379 u24 24) u40 40)⟩,⟨Z1334,(R (R Z4798 u72 72) u86 86),Z1334,Z1334⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5485 u87 87) u120 120),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z6732,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z573,Z4118,Z7588,Z573⟩,⟨(R u96 Z1538 96),Z4920,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2544 49),(R Z5699 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4308 u86 86),(R (R Z7751 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1848,(R Z5096 u87 87),Z1848,Z1848⟩,⟨(R u113 Z2743 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3498,Z6969,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z7007,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4362 u87 87),(R (R Z7801 u40 40) u104 104),(R u15 Z763 15)⟩,⟨Z1911,(R Z5135 u120 120),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6120,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3746,(R (R Z7195 u40 40) u104 104),(R u1 Z199 1)⟩,⟨Z1084,Z4718,Z1084,Z1084⟩,⟨(R Z2212 u44 44),(R Z5395 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3030 63),(R (R Z6544 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z470,(R Z3978 u72 72),(R (R Z7377 u40 40) u104 104),Z470⟩,⟨Z1387,(R Z4830 u72 72),Z1387,Z1387⟩,⟨(R u102 Z2394 102),(R Z5527 u26 26),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3201,Z6760,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z632 15),Z4170,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4967 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z5787 u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3335,(R Z6889 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7033,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4410 u26 26) u120 120),(R (R Z7832 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1975 102),Z5183,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2917 49),Z6228,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z249,Z3793,(R Z7237 u92 92),Z249⟩,⟨(R Z1150 u24 24),(R Z4746 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5421 u26 26) u87 87),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3075,(R (R Z6639 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z499,(R Z4030 u72 72),(R (R Z7437 u40 40) u104 104),Z499⟩,⟨Z1468,(R Z4866 u72 72),Z1468,Z1468⟩,⟨(R Z2504 u104 104),(R Z5576 u26 26),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3225,Z6791,Z3225,Z3225⟩⟩,⟨⟨Z688,(R (R Z4258 u26 26) u86 86),(R (R Z7690 u40 40) u104 104),Z688⟩,⟨Z1783,(R Z5033 u120 120),Z1783,Z1783⟩,⟨Z2645,Z5859,Z2645,Z2645⟩,⟨Z3397,(R (R Z6910 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7107 u92 92),Z88⟩,⟨(R u84 Z951 84),Z4496,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2083,(R (R (R Z5324 u86 86) u87 87) u120 120),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R (R Z6321 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,(R (R Z7265 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1285,(R Z4766 u72 72),Z1285,Z1285⟩,⟨Z2338,(R (R Z5451 u87 87) u120 120),Z2338,Z2338⟩,⟨(R u108 Z3114 108),Z6716,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4059 u86 86),(R (R Z7461 u40 40) u104 104),(R u79 Z543 79)⟩,⟨Z1508,(R Z4900 u72 72),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R Z5647 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z6840,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z712,(R Z4294 u86 86),Z7729,Z712⟩,⟨Z1814,(R Z5075 u86 86),Z1814,Z1814⟩,⟨Z2700,Z5960,Z2700,Z2700⟩,⟨Z3460,(R Z6934 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3697,(R (R Z7152 u40 40) u104 104),Z146⟩,⟨Z1027,(R Z4638 u120 120),Z1027,Z1027⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5349 u86 86) u120 120),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3001 106),(R Z6456 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7296,(R u1 Z414 1)⟩,⟨(R Z1338 u92 92),(R (R Z4803 u72 72) u87 87),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u102 Z2376 102),(R Z5498 u87 87),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3165 127),Z6739,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4127 u86 86),Z7602,(R Z587 u44 44)⟩,⟨(R Z1551 u86 86),(R Z4942 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2548 49),Z5704,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6862,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4316 u26 26) u87 87),Z7763,(R u15 Z739 15)⟩,⟨(R u108 Z1859 108),(R Z5101 u87 87),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2753,Z6040,Z2753,Z2753⟩,⟨Z3505,(R Z6976 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,Z7013,(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4366 u87 87),Z7812,(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1957 102),Z5151,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),(R (R Z6143 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,Z7200,(R u1 Z213 1)⟩,⟨Z1094,(R Z4728 u120 120),Z1094,Z1094⟩,⟨(R u108 Z2223 108),(R Z5408 u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),Z6568,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z3990 u72 72) u87 87),(R Z7411 u92 92),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4837 u72 72),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5531 u26 26),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,Z6764,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z647 79),(R Z4178 u120 120),(R Z7657 u92 92),(R u79 Z647 79)⟩,⟨(R Z1735 u38 38),(R Z4978 u26 26),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2607 49),Z5830,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3601,Z7038,(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4420 u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1990,Z5188,Z1990,Z1990⟩,⟨(R u49 Z2927 49),Z6252,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z261,Z3800,Z7245,Z261⟩,⟨Z1235,(R Z4750 u72 72),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5427 u26 26) u87 87),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3086,(R (R Z6647 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4038 u72 72) u120 120),Z7443,(R u106 Z503 106)⟩,⟨Z1478,(R (R Z4880 u72 72) u120 120),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R (R Z5581 u26 26) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3229,Z6812,Z3229,Z3229⟩⟩,⟨⟨Z692,(R Z4264 u86 86),Z7696,Z692⟩,⟨Z1788,Z5047,Z1788,Z1788⟩,⟨Z2658,Z5864,Z2658,Z2658⟩,⟨Z3415,Z6915,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3660,(R (R Z7121 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z999 84),(R Z4504 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2105 u42 42),(R (R Z5328 u26 26) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2976,Z6336,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R (R Z7276 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1320,(R (R Z4786 u72 72) u86 86),Z1320,Z1320⟩,⟨Z2345,(R Z5467 u87 87),Z2345,Z2345⟩,⟨(R u63 Z3127 63),Z6722,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4068 u26 26),(R (R Z7472 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z4905 u86 86),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u113 Z2535 113),Z5652,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z6845,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,(R Z4299 u86 86),Z7737,Z718⟩,⟨Z1821,(R (R Z5085 u86 86) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2713 49),Z5972,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3465,(R (R Z6939 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z156,Z3704,(R (R Z7157 u40 40) u104 104),Z156⟩,⟨Z1045,Z4692,Z1045,Z1045⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5359 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3005 106),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,Z7305,(R u65 Z434 65)⟩,⟨Z1343,(R (R Z4812 u72 72) u87 87),Z1343,Z1343⟩,⟨(R u106 Z2380 106),(R (R Z5503 u87 87) u120 120),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3182,Z6744,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z595 108),(R Z4134 u26 26),(R (R Z7616 u40 40) u104 104),(R u108 Z595 108)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z4949 u86 86) u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2568 113),Z5764,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,(R (R Z6867 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R Z4324 u87 87),(R (R Z7769 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1885,(R Z5107 u26 26),Z1885,Z1885⟩,⟨Z2766,Z6060,Z2766,Z2766⟩,⟨Z3521,(R Z6981 u92 92),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z6992,(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4354 u87 87),(R (R Z7781 u40 40) u104 104),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),(R Z5113 u26 26),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2778 u38 38),Z6080,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u84 Z175 84),Z3721,Z7185,(R u84 Z175 84)⟩,⟨(R (R Z1071 u86 86) u87 87),Z4704,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5378 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3011 106),(R (R Z6507 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R (R Z7346 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z4820 u26 26) u72 72),Z1356,Z1356⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z5508 u87 87),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3194,(R Z6752 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z609 108),Z4142,(R Z7637 u92 92),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4958 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z5780 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3323,Z6878,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R (R Z7020 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z811,(R Z4376 u26 26),(R (R Z7821 u40 40) u104 104),Z811⟩,⟨(R u102 Z1968 102),Z5156,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2881 u24 24),Z6184,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7228 u92 92),(R u65 Z232 65)⟩,⟨(R Z1099 u24 24),(R (R Z4736 u72 72) u87 87),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5413 u86 86),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3057 127),Z6596,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z3996 u26 26) u72 72),(R Z7423 u92 92),(R u106 Z489 106)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4846 u72 72) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5550 u26 26),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3218,Z6778,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z659 79),Z4186,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u79 Z659 79)⟩,⟨(R u102 Z1751 102),(R Z4999 u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2623 113),(R Z5835 u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z6902,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R Z7061 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z4456,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2019,(R (R (R Z5313 u26 26) u86 86) u87 87),Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z6272,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3823,Z7254,(R (R Z294 u72 72) u86 86)⟩,⟨Z1264,(R Z4756 u72 72),Z1264,Z1264⟩,⟨Z2300,(R Z5435 u87 87),Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z6668,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4047 u72 72),Z7451,(R u15 Z513 15)⟩,⟨Z1491,(R Z4893 u72 72),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z5586 u26 26),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),Z6830,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R Z4275 u86 86),(R (R Z7714 u40 40) u104 104),Z702⟩,⟨Z1798,Z5052,Z1798,Z1798⟩,⟨(R Z2671 u20 20),(R Z5869 u120 120),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3437,Z6921,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z7131,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4572,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u106 Z2115 106),(R (R Z5336 u26 26) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6412,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3859,Z7287,(R (R Z376 u24 24) u40 40)⟩,⟨Z1331,(R (R Z4795 u72 72) u86 86),Z1331,Z1331⟩,⟨Z2358,(R Z5472 u87 87),Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6729,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z565,(R Z4111 u120 120),Z7488,Z565⟩,⟨(R u96 Z1530 96),Z4917,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2541,Z5671,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z6852,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z723,(R (R Z4304 u86 86) u120 120),Z7745,Z723⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5090 u87 87),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2732 113),Z5996,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,Z6961,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,Z7000,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z4359 u87 87) u120 120),(R (R Z7797 u40 40) u104 104),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),(R Z5124 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,Z6104,Z2806,Z2806⟩⟩,⟨⟨(R u84 Z187 84),Z3735,Z7191,(R u84 Z187 84)⟩,⟨Z1081,(R Z4712 u120 120),Z1081,Z1081⟩,⟨Z2203,(R Z5392 u86 86),Z2203,Z2203⟩,⟨(R u63 Z3023 63),Z6540,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z455,Z3886,Z7359,Z455⟩,⟨Z1381,(R (R Z4824 u26 26) u72 72),Z1381,Z1381⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5522 u26 26),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3198,Z6756,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z621 15),Z4158,(R Z7642 u92 92),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4964 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2593,Z5784,Z2593,Z2593⟩,⟨Z3327,Z6882,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3586,Z7026,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4406 u26 26),(R (R Z7829 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5171,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6207 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R Z7234 u92 92),(R u65 Z239 65)⟩,⟨Z1142,(R Z4741 u72 72),Z1142,Z1142⟩,⟨(R u108 Z2276 108),(R Z5417 u86 86),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3068,(R (R Z6631 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z496,(R Z4004 u72 72),(R Z7433 u92 92),Z496⟩,⟨Z1456,(R Z4862 u72 72),Z1456,Z1456⟩,⟨(R Z2477 u44 44),(R Z5565 u26 26),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3222,Z6784,Z3222,Z3222⟩⟩,⟨⟨Z676,(R (R Z4255 u86 86) u87 87),(R Z7684 u92 92),Z676⟩,⟨Z1770,(R Z5018 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z5856,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,Z6907,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R (R Z7075 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z939 u20 20),Z4476,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z5319 u86 86) u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6304 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,Z7262,(R u15 Z308 15)⟩,⟨Z1277,(R Z4763 u72 72),Z1277,Z1277⟩,⟨Z2319,(R Z5446 u87 87),Z2319,Z2319⟩,⟨Z3108,Z6713,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z524 15),Z4052,Z7458,(R u15 Z524 15)⟩,⟨(R Z1497 u95 95),(R Z4897 u72 72),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2528 113),Z5639,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),Z6836,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z4284 u86 86),Z7719,Z708⟩,⟨Z1810,Z5056,Z1810,Z1810⟩,⟨(R u84 Z2689 84),Z5918,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3455,Z6930,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R (R Z7138 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4580 u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2135,(R Z5344 u86 86),Z2135,Z2135⟩,⟨Z2995,Z6444,Z2995,Z2995⟩⟩,⟨⟨Z406,Z3864,Z7292,Z406⟩,⟨(R Z1335 u92 92),(R (R (R Z4799 u26 26) u72 72) u87 87),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5486 u87 87),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),Z6733,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z577,Z4120,(R (R Z7590 u40 40) u104 104),Z577⟩,⟨(R u96 Z1539 96),(R (R Z4937 u86 86) u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2545 49),Z5701,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),Z6857,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4310 u86 86),(R (R Z7752 u40 40) u104 104),(R u15 Z732 15)⟩,⟨(R u108 Z1852 108),(R Z5098 u87 87),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2744 113),Z6016,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,(R Z6971 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R (R Z7009 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z4363 u87 87),(R (R Z7802 u40 40) u104 104),(R u15 Z765 15)⟩,⟨Z1913,Z5136,Z1913,Z1913⟩,⟨(R u63 Z2815 63),(R Z6124 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3747,Z7196,(R u1 Z200 1)⟩,⟨Z1085,Z4720,Z1085,Z1085⟩,⟨(R Z2214 u44 44),(R Z5396 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3031 63),Z6548,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z3980 u72 72),(R (R Z7380 u40 40) u104 104),(R Z480 u26 26)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4832 u72 72),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2401,(R Z5528 u26 26),Z2401,Z2401⟩,⟨Z3203,Z6761,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),Z4172,(R Z7648 u92 92),(R u15 Z634 15)⟩,⟨Z1712,(R Z4974 u26 26),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z5788,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3341,Z6891,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z7034,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4411 u26 26) u120 120),Z7852,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5184 u120 120),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2920 49),Z6232,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z250,Z3794,Z7238,Z250⟩,⟨(R Z1151 u24 24),(R Z4747 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5423 u26 26) u87 87),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3080,(R (R Z6640 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z500 106),(R Z4032 u72 72),Z7440,(R u106 Z500 106)⟩,⟨Z1470,(R Z4867 u72 72),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z5577 u26 26),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,Z6808,Z3226,Z3226⟩⟩,⟨⟨Z689,(R (R Z4259 u26 26) u86 86),Z7693,Z689⟩,⟨Z1785,Z5034,Z1785,Z1785⟩,⟨Z2647,(R Z5860 u120 120),Z2647,Z2647⟩,⟨Z3399,Z6911,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u1 Z90 1)⟩,⟨(R u84 Z952 84),Z4498,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2096,(R (R Z5325 u86 86) u87 87),Z2096,Z2096⟩,⟨Z2961,(R (R Z6323 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z317 15),Z3842,(R (R Z7272 u40 40) u104 104),(R u15 Z317 15)⟩,⟨Z1286,(R Z4767 u72 72),Z1286,Z1286⟩,⟨Z2342,(R Z5452 u87 87),Z2342,Z2342⟩,⟨(R Z3119 u92 92),Z6718,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4060 u86 86),(R (R Z7468 u40 40) u104 104),(R u79 Z544 79)⟩,⟨Z1509,(R (R Z4901 u72 72) u120 120),Z1509,Z1509⟩,⟨(R u113 Z2532 113),Z5648,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,(R Z4296 u86 86),Z7730,Z714⟩,⟨Z1815,(R Z5078 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2705 49),Z5964,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3462,Z6935,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z148,Z3699,(R (R Z7154 u40 40) u104 104),Z148⟩,⟨Z1032,Z4646,Z1032,Z1032⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5350 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3002,(R Z6460 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z3874,Z7297,(R u1 Z415 1)⟩,⟨Z1339,(R (R Z4809 u72 72) u87 87),Z1339,Z1339⟩,⟨Z2377,(R Z5499 u87 87),Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z6740,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4128 u86 86),(R (R Z7612 u40 40) u104 104),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4944 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5705 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z6863 u40 40) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4318 u87 87),Z7766,(R u15 Z741 15)⟩,⟨(R u108 Z1864 108),(R Z5102 u26 26),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2755,Z6043,Z2755,Z2755⟩,⟨Z3506,(R Z6978 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,Z7015,(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z4367 u87 87),Z7814,(R u79 Z788 79)⟩,⟨(R u102 Z1958 102),Z5152,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2849 127),(R (R Z6144 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,Z7201,(R u65 Z221 65)⟩,⟨Z1095,Z4730,Z1095,Z1095⟩,⟨(R u108 Z2224 108),(R (R Z5409 u86 86) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),(R (R Z6575 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z3992 u72 72) u87 87),Z7412,(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1393 u95 95),(R Z4839 u72 72),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5543 u26 26),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,Z6768,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z648 79),(R Z4180 u120 120),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u79 Z648 79)⟩,⟨(R Z1736 u42 42),Z4987,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2609 49),Z5831,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3355,Z6897,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,Z7043,(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4424,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2001 u40 40),Z5189,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),Z6256,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3810,Z7246,(R Z270 u38 38)⟩,⟨Z1254,(R (R Z4752 u72 72) u86 86),Z1254,Z1254⟩,⟨(R u108 Z2287 108),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3092 u44 44),(R (R Z6648 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4040 u72 72) u120 120),Z7444,(R u106 Z504 106)⟩,⟨Z1479,(R Z4881 u72 72),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z5582 u26 26),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),Z6815,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R Z4266 u86 86),(R (R Z7698 u40 40) u104 104),Z693⟩,⟨Z1789,(R Z5048 u120 120),Z1789,Z1789⟩,⟨Z2664,Z5865,Z2664,Z2664⟩,⟨Z3417,Z6916,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7126,(R u65 Z115 65)⟩,⟨(R u84 Z1000 84),Z4506,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2107 u42 42),(R (R Z5330 u26 26) u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),Z6344,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,(R (R Z7277 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1321,(R (R Z4787 u72 72) u86 86),Z1321,Z1321⟩,⟨Z2347,(R Z5468 u87 87),Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R (R Z6724 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4076,(R (R Z7473 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R (R Z1522 u26 26) u32 32),(R Z4906 u87 87),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2536 113),Z5666,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),Z6846,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,(R Z4300 u86 86),Z7738,Z719⟩,⟨Z1822,(R Z5086 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2718 49),Z5979,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3467,Z6943,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3706,Z7168,Z159⟩,⟨Z1046,Z4694,Z1046,Z1046⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5360 u86 86) u120 120),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3007 106),(R Z6472 u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R (R Z7325 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1344,(R (R Z4813 u26 26) u72 72),Z1344,Z1344⟩,⟨(R u106 Z2381 106),(R Z5504 u87 87),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3185,Z6745,Z3185,Z3185⟩⟩,⟨⟨(R u108 Z600 108),(R Z4136 u26 26),(R (R Z7617 u40 40) u104 104),(R u108 Z600 108)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z4950 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2569 113),(R Z5765 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R (R Z6868 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R Z4332 u87 87),(R (R Z7776 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1886,(R Z5109 u26 26),Z1886,Z1886⟩,⟨Z2768,Z6064,Z2768,Z2768⟩,⟨Z3524,(R (R Z6985 u40 40) u104 104),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35984 ok35984)
