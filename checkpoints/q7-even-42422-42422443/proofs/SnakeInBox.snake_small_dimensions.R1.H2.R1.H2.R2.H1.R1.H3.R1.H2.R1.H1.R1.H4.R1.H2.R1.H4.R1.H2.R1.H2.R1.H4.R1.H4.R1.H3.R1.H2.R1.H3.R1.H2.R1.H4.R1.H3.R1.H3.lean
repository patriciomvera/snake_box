import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s25051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13690830883) (lf 57349) (lf 57349)) (node (lf 417827) (lf 13825065000) (lf 417827) (lf 417827)) (node (lf 66526963769369) (lf 122609103093780) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255135803) (lf 129750157590548) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403029131) (lf 123154966773776) (lf 10403029131) (lf 10403029131)) (node (lf 135252682399910) (lf 1135043453861691436) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827031) (lf 1044957722250641476) (lf 1827031) (lf 1827031)) (node (lf 9482761497348356702400) (lf 120954064437298) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 3422773267) (lf 7527136356769936703512) (lf 3422773267) (lf 3422773267)) (node (lf 12027664488512300269574) (lf 9150512907644345892928) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 747672308692598792) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162419)) (node (node (lf 8043618171440365453450) (lf 113260167282716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8707854107422429315212) (lf 138554572243056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 909804095509299212) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3440993))) (node (node (node (lf 872488965) (lf 702640709391581200) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1135043453861691432) (lf 57727112241161) (lf 57727112241161)) (node (lf 104576584825608357357961242) (lf 122606687027238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599021) (lf 8707745999584586399782) (lf 16980599021) (lf 16980599021))) (node (node (lf 42334217707533) (lf 702645107706527768) (lf 42334217707533) (lf 42334217707533)) (node (lf 11585104751532957909018) (lf 131953073193006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876647) (lf 122608835002438) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 990902974870536248) (lf 3293449) (lf 3293449))) (node (node (lf 3691192343) (lf 9150512885654113337368) (lf 3691192343) (lf 3691192343)) (node (lf 15638143173) (lf 113263388508236) (lf 15638143173) (lf 15638143173)) (node (lf 16846266603) (lf 882780298319167496) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 990879889489084556) (lf 9298239962830412316700) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1974477) (lf 630578720997998600) (lf 1974477) (lf 1974477)) (node (lf 16577880275) (lf 7969903243938975268876) (lf 16577880275) (lf 16577880275)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 963849490866176016) (lf 2617368583) (lf 2617368583)) (node (lf 164933992292394) (lf 927847081589604396) (lf 164933992292394) (lf 164933992292394)) (node (lf 53332555816989) (lf 1044928579018416170) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 990885382684344362) (lf 2105595) (lf 2105595))) (node (node (lf 1140973575) (lf 918817891967893528) (lf 1140973575) (lf 1140973575)) (node (lf 516151) (lf 113261912113206) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1062968266563772504) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 8560199085085080240196) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 819740897712603164) (lf 13745439023113) (lf 13745439023113)) (node (lf 120410282221707) (lf 8855446073854818779212) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 8707836055084459556872) (lf 62129722466349) (lf 62129722466349)) (lf 3342663)) (node (node (lf 1269903) (lf 1008901980485435432) (lf 1269903) (lf 1269903)) (node (lf 12470512453668770955282) (lf 76972189450252) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 972868784883023892) (lf 16712130791) (lf 16712130791)) (lf 3375481))) (node (node (node (lf 9739988966106397196292) (lf 100065222246416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953444497) (lf 1080977167783411756) (lf 12953444497) (lf 12953444497)) (node (lf 139103053766861) (lf 118760074313784) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 127550328602674) (lf 8658067521) (lf 8658067521))) (node (node (lf 1224996691971784712) (lf 1116976278525018136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 680003) (lf 8855364999165921312826) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 630578718380752904) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8560280153176907939914) (lf 3162407) (lf 3162407))) (node (node (lf 118757994471574) (lf 100066027552796) (lf 118757994471574) (lf 118757994471574)) (node (lf 59928551661581) (lf 9150666037728258162766) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 7453232280287582666764) (lf 7584211047) (lf 7584211047)) (lf 3359063)) (node (node (lf 6509830169) (lf 1116994970222805032) (lf 6509830169) (lf 6509830169)) (node (lf 103367511432038939215052822) (lf 990868890211549196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 127550328602644) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 16107044931) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 14630469672) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709622509721) (lf 122610311200788) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846315739) (lf 91263223611430) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624270987) (lf 8265105194513416765456) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558553) (lf 7527136368864564609070) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695256) (lf 122608700784708) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3219847) (lf 891820483057057848) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 8855301930079440338968) (lf 14161207443) (lf 14161207443)) (node (lf 15503909063) (lf 123158187999296) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 8707610875103090622472) (lf 16712016101) (lf 16712016101)) (lf 3424567)) (node (node (lf 51129237069837) (lf 8855364982673246896156) (lf 51129237069837) (lf 51129237069837)) (node (lf 12322920488879339913230) (lf 8855446081551400173658) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 1044912086343680012) (lf 1974511) (lf 1974511)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 85771570872336) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 1008901980485435436) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003542139083) (lf 1004413778718703654) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980484317) (lf 8560280133385698639910) (lf 16980484317) (lf 16980484317))) (node (node (lf 81000834017446539126980612) (lf 7600761203478323494936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004372998013082) (lf 9150593962542034059310) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942115) (lf 1004423676739420234) (lf 942115) (lf 942115)) (node (lf 3260685) (lf 990910671452045368) (lf 3260685) (lf 3260685))) (node (node (lf 5838921751) (lf 123155503644696) (lf 5838921751) (lf 5838921751)) (node (lf 1777801) (lf 9150512914241415659596) (lf 1777801) (lf 1777801)) (node (lf 16040943787) (lf 1044909887320424456) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 221207) (lf 102258474057768) (lf 221207) (lf 221207)) (node (lf 16174915729) (lf 1004393985495842824) (lf 16174915729) (lf 16174915729)) (node (lf 13724936103172250681444) (lf 909804098328018956) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375473))) (node (node (node (lf 10134560903) (lf 1134986279256391696) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 1116998268757737516) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057741) (lf 107758515421234) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 7453367404769078444074) (lf 2105535) (lf 2105535))) (node (node (lf 5301723143) (lf 1080947480969150488) (lf 5301723143) (lf 5301723143)) (node (lf 1564855) (lf 136351656640566) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1062972122370768988) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 8560262135479863541828) (lf 3522841) (lf 3522841))) (node (node (lf 48929945329673) (lf 10469310492) (lf 48929945329673) (lf 48929945329673)) (node (lf 8634004080183119200394) (lf 9298276018015710412876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016382146554406048989228) (lf 8707908112678497615880) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260747)) (node (node (lf 1564823) (lf 918834384642424872) (lf 1564823) (lf 1564823)) (node (lf 981902380672499858) (lf 765688908842614796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 972870983906312212) (lf 16577880247) (lf 16577880247)) (lf 3539321))) (node (node (node (lf 10268778631) (lf 8265006115321614434320) (lf 10268778631) (lf 10268778631)) (node (lf 16107700398) (lf 14630469676) (lf 16107700398) (lf 16107700398)) (node (lf 139103053652125) (lf 7785406520) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969249) (lf 909834881834975282) (lf 8657969249) (lf 8657969249))) (node (node (lf 88520417976457) (lf 8264925054926368129048) (lf 88520417976457) (lf 88520417976457)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 8117197971152999383048) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 8707854113463434182744) (lf 3162411) (lf 3162411))) (node (node (lf 3959660571) (lf 7527136358968959959068) (lf 3959660571) (lf 3959660571)) (node (lf 15906480331) (lf 123159664394326) (lf 15906480331) (lf 15906480331)) (node (lf 7449731119) (lf 8707610877302113878028) (lf 7449731119) (lf 7449731119)) (lf 3178841)) (node (node (lf 10805813401) (lf 12885426216) (lf 10805813401) (lf 10805813401)) (node (lf 118211661586583) (lf 1062926485121916940) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185305) (lf 972885277557686292) (lf 141303956185305) (lf 141303956185305)) (lf 9663963152)))) (node (node (node (node (lf 1138821) (lf 684626311150501904) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 16912449576) (lf 127005875364007) (lf 127005875364007)) (node (lf 16711950553) (lf 7785144340) (lf 16711950553) (lf 16711950553)) (node (lf 2072701) (lf 882796790993584166) (lf 2072701) (lf 2072701))) (node (node (lf 7453250302387237781643) (lf 8265123208911926280208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136281) (lf 112161863598126) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450662432) (lf 972886377539240006) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 990899676335603768) (lf 3285391) (lf 3285391))) (node (node (lf 10182728842672787832836) (lf 112160387203096) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14564253893) (lf 8855401031261475225664) (lf 14564253893) (lf 14564253893)) (node (lf 7449976939) (lf 8560054936911655288840) (lf 7449976939) (lf 7449976939)) (lf 3359035)) (node (node (lf 10478164982626875818004) (lf 119857237147676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8781650092016033906830) (lf 9298276037806919712880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974505) (lf 7969876222341210996748) (lf 1974505) (lf 1974505)) (lf 3309923))) (node (node (node (lf 1155205) (lf 9297861653864642740240) (lf 1155205) (lf 1155205)) (node (lf 102816082649227) (lf 12214255660) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029675210) (lf 1044940128051331110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 93462246866986) (lf 1056879) (lf 1056879))) (node (node (lf 112710479093893) (lf 8855139800492854706200) (lf 112710479093893) (lf 112710479093893)) (node (lf 2072763) (lf 7527136373262611120182) (lf 2072763) (lf 2072763)) (node (lf 1990885) (lf 111058459811914) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 1044956066809086008) (lf 3408145) (lf 3408145))) (node (node (lf 14429659287) (lf 9298140881439586730008) (lf 14429659287) (lf 14429659287)) (node (lf 50033081294923) (lf 131955086458956) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 7969876220142187741192) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741)) (node (node (lf 778255) (lf 360488) (lf 778255) (lf 778255)) (node (lf 1080987069697327248) (lf 1004413776705437704) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1675407239156768868) (lf 972854493111320588) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 927820693310373904) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 963882476215304236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839492374438441861196) (lf 122610311200818) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2023663) (lf 945849388021465130) (lf 2023663) (lf 2023663))) (node (node (lf 11745222791) (lf 837753097467297816) (lf 11745222791) (lf 11745222791)) (node (lf 1441222253865320504) (lf 9298167919530025418806) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15906676933) (lf 1062977070374420584) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 990899677946413124) (lf 3490077) (lf 3490077))) (node (node (lf 84628054144109948558278664) (lf 1134992876326158364) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 51132458688581) (lf 131955220676686) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 909804095509004300) (lf 139104127590605) (lf 139104127590605)) (lf 3457359)) (node (node (lf 8191210140627507527822) (lf 1080963973643681832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1761367) (lf 882782499154460684) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 107756703334420) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3391869))) (node (node (node (lf 1138699) (lf 8265060158517142978576) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 16912449580) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1135030266232406172) (lf 909834883244310596) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050865) (lf 1044942872669356082) (lf 17249050865) (lf 17249050865))) (node (node (lf 1187981) (lf 100065759117336) (lf 1187981) (lf 1187981)) (node (lf 11953940561512599404548) (lf 9150666026733141884986) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 765686706262409224) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 1062977063193772136) (lf 3326251) (lf 3326251))) (node (node (lf 10537361555) (lf 9298023790048298139676) (lf 10537361555) (lf 10537361555)) (node (lf 14832738501) (lf 123159932829786) (lf 14832738501) (lf 14832738501)) (node (lf 16175194287) (lf 882782497342373900) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 12953329817) (lf 1135012667535654952) (lf 12953329817) (lf 12953329817)) (node (lf 8191327264458147414166) (lf 105014500835348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708339416) (lf 1062960569982205972) (lf 136905708339416) (lf 136905708339416)) (lf 10469269532)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (node (lf 126456052375686) (lf 1117015860944044072) (lf 126456052375686) (lf 126456052375686)) (node (lf 1117015867454570648) (lf 860280998456541222) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14020102025499227619436) (lf 91267250192422) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 24740957888523) (lf 9150666003643397701648) (lf 24740957888523) (lf 24740957888523)) (node (lf 66524279021593) (lf 9150512897748741242926) (lf 66524279021593) (lf 66524279021593)) (node (lf 9445746397716005191840) (lf 1044943972181205062) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3350935) (lf 972886377069330488) (lf 3350935) (lf 3350935))) (node (node (lf 1243008891726479364) (lf 9150503878454858579992) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 14564253833) (lf 9298167925027583557696) (lf 14564253833) (lf 14564253833)) (node (lf 7449960491) (lf 972852292208705544) (lf 7449960491) (lf 7449960491)) (lf 3522875)) (node (node (lf 10537361549) (lf 138548935098396) (lf 10537361549) (lf 10537361549)) (node (lf 1843407) (lf 122609103093823) (lf 1843407) (lf 1843407)) (node (lf 7852679251) (lf 882782500563746828) (lf 7852679251) (lf 7852679251)) (lf 3260777))) (node (node (node (lf 1006706695) (lf 864770297587630096) (lf 1006706695) (lf 1006706695)) (node (lf 128654538793098) (lf 1135007169977434156) (lf 128654538793098) (lf 128654538793098)) (node (lf 9224371956382669815962) (lf 882798991828877354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 93466273398826) (lf 974959) (lf 974959))) (node (node (lf 918820095354028164) (lf 783709901133512728) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2072733) (lf 9150449851752004452406) (lf 2072733) (lf 2072733)) (node (lf 1990891) (lf 1044957723190165586) (lf 1990891) (lf 1990891)) (node (lf 3424531) (lf 127551134302264) (lf 3424531) (lf 3424531))) (node (node (lf 14429642887) (lf 9150666008041444212760) (lf 14429642887) (lf 14429642887)) (node (lf 99739700883462732043010058) (lf 8855401037858544992332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792478765) (lf 7969903241739952013320) (lf 68726792478765) (lf 68726792478765)) (lf 3211591)) (node (node (lf 1319055) (lf 138546786959400) (lf 1319055) (lf 1319055)) (node (lf 63227757748243) (lf 1044909887320743944) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147447) (lf 8707908114877520871436) (lf 8121147447) (lf 8121147447)) (lf 3195253))) (node (node (node (lf 1122313) (lf 1116971880478507024) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 1135019264605519916) (lf 11745419407) (lf 11745419407)) (node (lf 12839492374438441746460) (lf 107758515421240) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 9445859000902036996286) (lf 111055640920114) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143082815497) (lf 10200907800) (lf 18143082815497) (lf 18143082815497)) (node (lf 2105537) (lf 9150449853951027707962) (lf 2105537) (lf 2105537)) (node (lf 7449944167) (lf 630578715964833800) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 8707854103567829532742) (lf 3440927) (lf 3440927))) (node (node (lf 119307280507017) (lf 95667980976156) (lf 119307280507017) (lf 119307280507017)) (node (lf 51132458688525) (lf 8265123242996786741326) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135037413930598604) (lf 1062926485121302540) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195219)) (node (node (lf 4362346525) (lf 918836583665713192) (lf 4362346525) (lf 4362346525)) (node (lf 65426781003847) (lf 909804096918732812) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077785) (lf 108856349229076) (lf 66528306077785) (lf 66528306077785)) (lf 3506557))) (node (node (node (lf 2885804043) (lf 9150512881256066826256) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 1080987063388209196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 1004421477313478724) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 111058459639858) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 7084387477402337886232) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 972852292208459784) (lf 66527500738601) (lf 66527500738601)) (lf 3359023)) (node (node (lf 14698111123) (lf 8265060165114212745244) (lf 14698111123) (lf 14698111123)) (node (lf 14832738445) (lf 131956428636256) (lf 14832738445) (lf 14832738445)) (node (lf 62129856946281) (lf 1062926485121548300) (lf 62129856946281) (lf 62129856946281)) (lf 3277149)) (node (node (lf 15101075617) (lf 1008918473160097832) (lf 15101075617) (lf 15101075617)) (node (lf 1777753) (lf 4228317204) (lf 1777753) (lf 1777753)) (node (lf 8389615731) (lf 118755041148948) (lf 8389615731) (lf 8389615731)) (lf 112155286667299))))) (node (node (node (node (node (lf 155653) (lf 1117004865827602467) (lf 155653) (lf 155653)) (node (lf 1876101) (lf 1008919572671741992) (lf 1876101) (lf 1876101)) (node (lf 1549304248956297302) (lf 122609640030228) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599027) (lf 765703199876530214) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476770955) (lf 131951059927056) (lf 11476770955) (lf 11476770955)) (node (lf 135252682399894) (lf 8264961095818015064110) (lf 135252682399894) (lf 135252682399894)) (node (lf 1827023) (lf 1062957271447494724) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1062977062656868402) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 7600923333064909127704) (lf 5570256915) (lf 5570256915)) (node (lf 12027736546106338197510) (lf 9298086860234290741312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 7231871349203642138632) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277107)) (node (node (lf 1286173) (lf 7896134290838605381660) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 138555109113976) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 945832893065134092) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473761))) (node (node (node (lf 1409359877) (lf 7084252365015470014480) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 918829986595848236) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825607806998102042) (lf 882810541465698342) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599005) (lf 8560262118987189125158) (lf 16980599005) (lf 16980599005))) (node (node (lf 42334217805837) (lf 6715317487938654404632) (lf 42334217805837) (lf 42334217805837)) (node (lf 11585104751532957843482) (lf 136351119769646) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942183) (lf 972888576562495562) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 1044946171204288568) (lf 3326217) (lf 3326217))) (node (node (lf 5838675991) (lf 9298086838244058185752) (lf 5838675991) (lf 5838675991)) (node (lf 14564237449) (lf 8043708269816829296716) (lf 14564237449) (lf 14564237449)) (node (lf 15906726091) (lf 909801896486043656) (lf 15906726091) (lf 15906726091)) (lf 3473729)) (node (node (lf 270363) (lf 9298275991627431346204) (lf 270363) (lf 270363)) (node (lf 1679505) (lf 1004379691844468744) (lf 1679505) (lf 1679505)) (node (lf 16846315731) (lf 8117477196528920117260) (lf 16846315731) (lf 16846315731)) (lf 3342701))) (node (node (node (lf 4764917767) (lf 1008885487810969616) (lf 4764917767) (lf 4764917767)) (node (lf 164933992292364) (lf 12885426220) (lf 164933992292364) (lf 164933992292364)) (node (lf 68725718605901) (lf 93466273767466) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 1044928579018096682) (lf 2105591) (lf 2105591))) (node (node (lf 3154255887) (lf 927825091356852248) (lf 3154255887) (lf 3154255887)) (node (lf 516143) (lf 9150512902146787754038) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 122610042962008) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 8707773037675025088580) (lf 3375385) (lf 3375385))) (node (node (lf 48929945346069) (lf 864776894657396764) (lf 48929945346069) (lf 48929945346069)) (node (lf 120410416439435) (lf 9150593979034708475980) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 972852294088065032) (lf 68726792233005) (lf 68726792233005)) (lf 3162443)) (node (node (lf 1564827) (lf 1135002771930857512) (lf 1564827) (lf 1564827)) (node (lf 120410953375891) (lf 122604941901836) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 91267250044948) (lf 16712130775) (lf 16712130775)) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 9150404794865009737744) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174817455) (lf 1117005965339246636) (lf 16174817455) (lf 16174817455)) (node (lf 139103053766813) (lf 122610042732600) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 129749620293682) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971768328) (lf 1134990677302935576) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1614019) (lf 117660227125306) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 8707854105766852788298) (lf 3309863) (lf 3309863))) (node (node (lf 118757524684936) (lf 9150404801462079504412) (lf 118757524684936) (lf 118757524684936)) (node (lf 59929625468941) (lf 9298239990318203011150) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 7969741114352389636108) (lf 7584211023) (lf 7584211023)) (lf 3424599)) (node (node (lf 4362346513) (lf 1135009369000722472) (lf 4362346513) (lf 4362346513)) (node (lf 135804250415315) (lf 1004423672578670604) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 129749620293652) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 16643981347) (lf 286739) (lf 286739)) (node (lf 56628540137479) (lf 15033172008) (lf 56628540137479) (lf 56628540137479)) (node (lf 16711885015) (lf 127558314950676) (lf 16711885015) (lf 16711885015)) (node (lf 16846250203) (lf 882796790993535014) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476885643) (lf 8855401004873196158992) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 105564793733166) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600517664) (lf 909835982755938374) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227907) (lf 909834881834975288) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 9150449835259330035736) (lf 14161240211) (lf 14161240211)) (node (lf 14430036103) (lf 131954281152576) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 765686707202113544) (lf 16712081641) (lf 16712081641)) (lf 3506487)) (node (node (lf 18143888187405) (lf 9150512887853136592924) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 1062926485121597452) (lf 16175177961) (lf 16175177961)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 8264843985735028801552) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 1080959575597105196) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510733373595) (lf 1004418176765280294) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 8707854085975643488294) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 81000834017453136196747268) (lf 85772107743256) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1581243) (lf 9150666020136072118318) (lf 1581243) (lf 1581243)) (node (lf 106994141370981130044981282) (lf 1044946171204460618) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 1044953867785797688) (lf 3293453) (lf 3293453))) (node (node (lf 10268893331) (lf 131951596797976) (lf 10268893331) (lf 10268893331)) (node (lf 1908873) (lf 117661435084876) (lf 1908873) (lf 1908873)) (node (lf 16846250187) (lf 1062924286098341896) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 221199) (lf 105557411594280) (lf 221199) (lf 221199)) (node (lf 1974497) (lf 74771019005960) (lf 1974497) (lf 1974497)) (node (lf 1675407239156768882) (lf 8117540246923703418892) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3408241))) (node (node (node (lf 11208302727) (lf 819734300642869264) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1135012667535654956) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332555702301) (lf 122608700391474) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 8560172049193664806954) (lf 2056439) (lf 2056439))) (node (node (lf 5301985295) (lf 1116976278524985368) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 138550679928886) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 120954064461916) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8707836088069808390212) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846101) (lf 1008892084880736284) (lf 48932092846101) (lf 48932092846101)) (node (lf 8634058123378647646346) (lf 117661569302606) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 1062924286635638792) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293515)) (node (node (lf 1826967) (lf 927841584031383592) (lf 1826967) (lf 1826967)) (node (lf 1089988771729391762) (lf 76970042261516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 1044928579017981972) (lf 16577781975) (lf 16577781975)) (lf 3187075))) (node (node (node (lf 10268778629) (lf 9150449830861283524624) (lf 10268778629) (lf 10268778629)) (node (lf 16107552912) (lf 15033172012) (lf 16107552912) (lf 16107552912)) (node (lf 1135030266232520908) (lf 14966227000) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8657969217) (lf 945863679390810162) (lf 8657969217) (lf 8657969217))) (node (node (lf 9731940489) (lf 7084369463003828371480) (lf 9731940489) (lf 9731940489)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 8707908156658962727000) (lf 3195179) (lf 3195179))) (node (node (lf 6107144219) (lf 105563585773596) (lf 6107144219) (lf 6107144219)) (node (lf 13758980237) (lf 131955757547606) (lf 13758980237) (lf 13758980237)) (node (lf 110620845065368920025317422) (lf 765688906225369100) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211609)) (node (node (lf 10805813393) (lf 1008911876090232872) (lf 10805813393) (lf 10805813393)) (node (lf 135804116164759) (lf 1062972117002059788) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315186392) (lf 1062957271447273492) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 83565836787736)))) (node (node (node (node (lf 1204357) (lf 6715299469142098378768) (lf 1204357) (lf 1204357)) (node (lf 100067236438150) (lf 1008923970718318632) (lf 100067236438150) (lf 100067236438150)) (node (lf 15101272217) (lf 12818743316) (lf 15101272217) (lf 15101272217)) (node (lf 68727732084845) (lf 909818389160460326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1155085) (lf 8855446040869469945872) (lf 1155085) (lf 1155085)) (node (lf 35737953443865) (lf 8855355985369596788782) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305049) (lf 1004421477447696454) (lf 15101305049) (lf 15101305049)) (node (lf 3293443) (lf 1044942872669356088) (lf 3293443) (lf 3293443))) (node (node (lf 10182728842672787832836) (lf 7896125281440327368728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1777863) (lf 9298122889031309770816) (lf 1777863) (lf 1777863)) (node (lf 7315742795) (lf 765686711228645384) (lf 7315742795) (lf 7315742795)) (lf 3391803)) (node (node (lf 10478164982626875817996) (lf 123155772080156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1695949) (lf 14965792788) (lf 1695949) (lf 1695949)) (node (lf 2105585) (lf 8117450174931155845132) (lf 2105585) (lf 2105585)) (lf 3342691))) (node (node (node (lf 13221601413) (lf 79167790317584) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 1008906378532012076) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191345281055680184474) (lf 105014501474342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 882798990016790570) (lf 1056863) (lf 1056863))) (node (node (lf 702640716170477700) (lf 9150287705672744402968) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1581213) (lf 7600923349557583544374) (lf 1581213) (lf 1581213)) (node (lf 1876163) (lf 972892974609006674) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1062970465587003448) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 8855446045267516456984) (lf 12282159251) (lf 12282159251)) (node (lf 58829979639883) (lf 136353133035596) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 8117450172732132589576) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 86441664369572614215221262) (lf 123151745122344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 945830694914506760) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8560280119092047478796) (lf 2023543) (lf 2023543)) (lf 3506545))) (node (node (node (lf 13355901063) (lf 9664036880) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 1008918473160097836) (lf 11745452199) (lf 11745452199)) (node (lf 12839366271999406604316) (lf 127558314950706) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2023647) (lf 8560262121186212380714) (lf 2023647) (lf 2023647))) (node (node (lf 13892968591) (lf 864774695634173976) (lf 13892968591) (lf 13892968591)) (node (lf 11806492703664705568800) (lf 9150666024534118629430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941733) (lf 127551134302303) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 8707908145663846449220) (lf 3522845) (lf 3522845))) (node (node (lf 84628054252200188107210772) (lf 918820090991181852) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 59928551710789) (lf 136353267253326) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 972854491231715340) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490127)) (node (node (lf 1318945) (lf 1116992771199516712) (lf 1318945) (lf 1318945)) (node (lf 48934106587207) (lf 1004410478438940684) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 118753161789460) (lf 2039929) (lf 2039929)) (lf 3416479))) (node (node (node (lf 1006739467) (lf 9150503874056812068880) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357025861650) (lf 1008923970718318636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1826911) (lf 1004413780731969604) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 1062957271447273522) (lf 17249050849) (lf 17249050849))) (node (node (lf 1187977) (lf 8264961083723387158552) (lf 1187977) (lf 1187977)) (node (lf 1459221259480481796) (lf 7600977398250670227520) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 74770146295816) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 10537361547) (lf 7600977378459460927516) (lf 10537361547) (lf 10537361547)) (node (lf 15906480325) (lf 131956025983066) (lf 15906480325) (lf 15906480325)) (node (lf 16040943791) (lf 972854491231961100) (lf 16040943791) (lf 16040943791)) (lf 3539291)) (node (node (lf 15100813465) (lf 927853678659469352) (lf 15100813465) (lf 15100813465)) (node (lf 9076798002144061571222) (lf 122606686879764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186392) (lf 111058459639828) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 7895891089861657165840) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 1135030259721961512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794139) (lf 105014500933670) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 7969876236634862157862) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 24740152582149) (lf 9298239956233342550032) (lf 24740152582149) (lf 24740152582149)) (node (lf 11511308769138242404392) (lf 117659421818926) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 843877) (lf 1044957722384859206) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 990900775847247928) (lf 3178761) (lf 3178761))) (node (node (lf 1243008891927830532) (lf 9298077831044803428376) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1777861) (lf 9150666030031676768320) (lf 1777861) (lf 1777861)) (node (lf 8255266891) (lf 1044909887320375304) (lf 8255266891) (lf 8255266891)) (lf 3350935)) (node (node (lf 14832345243) (lf 9150593952646429409308) (lf 14832345243) (lf 14832345243)) (node (lf 1974479) (lf 122609640030271) (lf 1974479) (lf 1974479)) (node (lf 7852679219) (lf 8560181039900245147660) (lf 7852679219) (lf 7852679219)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 918813493921382416) (lf 1543577607) (lf 1543577607)) (node (lf 128655344099466) (lf 918836583665713196) (lf 128655344099466) (lf 128655344099466)) (node (lf 1810525) (lf 891806191083634730) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 882798990016839722) (lf 909407) (lf 909407))) (node (node (lf 918820095555379332) (lf 819738698689347608) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 138551351525532) (lf 9298023804341949300790) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990851) (lf 1062964968028889170) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 129750157590584) (lf 3178773) (lf 3178773))) (node (node (lf 14429905047) (lf 9298239960631389061144) (lf 14429905047) (lf 14429905047)) (node (lf 99740291179273090748661770) (lf 9150548943038434689100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930661) (lf 8560199052099731406856) (lf 68727060930661) (lf 68727060930661)) (lf 3227975)) (node (node (lf 1564833) (lf 918829986595848232) (lf 1564833) (lf 1564833)) (node (lf 63228026183699) (lf 1044957718224109576) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986798647) (lf 1044912087149379596) (lf 7986798647) (lf 7986798647)) (lf 3277173))) (node (node (node (lf 22541666164743) (lf 1134986279256424464) (lf 22541666164743) (lf 22541666164743)) (node (lf 16040452263) (lf 13825065004) (lf 16040452263) (lf 16040452263)) (node (lf 123709890977997) (lf 122608700391480) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067577) (lf 115454224302130) (lf 8658067577) (lf 8658067577))) (node (node (lf 10035172900632860393480) (lf 963853888912719896) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 565315) (lf 112162668904506) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 6124949611188743929864) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 8117540281008563880010) (lf 3473695) (lf 3473695))) (node (node (lf 119307817394313) (lf 9297942725255005323292) (lf 119307817394313) (lf 119307817394313)) (node (lf 59928551710733) (lf 8855446074954330406990) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399366860) (lf 76973598736396) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3277139)) (node (node (lf 6509830173) (lf 12482723880) (lf 6509830173) (lf 6509830173)) (node (lf 47834326425623) (lf 1004413776973873164) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 111055640920084) (lf 66528306077753) (lf 66528306077753)) (lf 3539325))) (node (node (node (lf 2885902347) (lf 9298086833846011674640) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407757334) (lf 1117015860944044076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 990899676537126980) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 115456506216498) (lf 17248952545) (lf 17248952545))) (node (node (lf 1812111379) (lf 7527109335172172431384) (lf 1812111379) (lf 1812111379)) (node (lf 56630687948871) (lf 9150503900445091135552) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 1062924286098046984) (lf 66528037642281) (lf 66528037642281)) (lf 3408175)) (node (node (lf 12550627467) (lf 8855355975473992138780) (lf 12550627467) (lf 12550627467)) (node (lf 15906480269) (lf 136354475212896) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186217) (lf 76973598982156) (lf 70926084186217) (lf 70926084186217)) (lf 3318163)) (node (node (lf 8265006124671490523280) (lf 1080976068271767592) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 66526963769431) (lf 14965735444) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 120954064437268) (lf 8389615707) (lf 8389615707)) (lf 112155286855724))))) (node (node (node (node (node (lf 286725) (lf 14362001475) (lf 286725) (lf 286725)) (node (lf 1867908) (lf 1135020364117164072) (lf 1867908) (lf 1867908)) (node (lf 1549291054346977304) (lf 122610042732564) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980599019) (lf 7969759143044550311974) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624254603) (lf 136349106503696) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220062870) (lf 102266258800686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 1062972120760156228) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 127551134302258) (lf 3187075) (lf 3187075))) (node (node (lf 5570453523) (lf 105563317338136) (lf 5570453523) (lf 5570453523)) (node (lf 12027736550504384708614) (lf 117660629778496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860028456) (lf 7969741112153366380552) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309875)) (node (node (lf 15944730714125) (lf 8043708243428550230044) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435743043599) (lf 8265123247394833252438) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 972854491232010252) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 7526974222785304559632) (lf 4630585349) (lf 4630585349)) (node (lf 1333122668064743432) (lf 927837185984806956) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 121510733439179) (lf 1004410480183771174) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050861) (lf 8707836071577133973542) (lf 17249050861) (lf 17249050861))) (node (node (lf 80999653353768227677749252) (lf 7084252369413516525592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758555) (lf 138550143057966) (lf 12550758555) (lf 12550758555)) (node (lf 942187) (lf 1004421477716131914) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 1062960569982206008) (lf 3178765) (lf 3178765))) (node (node (lf 3691175955) (lf 117657945423896) (lf 3691175955) (lf 3691175955)) (node (lf 15637979273) (lf 8265069198701746569292) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 972852292208754696) (lf 15906726059) (lf 15906726059)) (lf 3506497)) (node (node (lf 270351) (lf 95660598984744) (lf 270351) (lf 270351)) (node (lf 16175079629) (lf 122604673466376) (lf 16175079629) (lf 16175079629)) (node (lf 68727597867123) (lf 8560199054298754662412) (lf 68727597867123) (lf 68727597867123)) (lf 3211631))) (node (node (node (lf 4765048839) (lf 1080943082922639376) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1008911876090232876) (lf 1433647) (lf 1433647)) (node (lf 51133398229021) (lf 14965735474) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 1062942977796014122) (lf 2105583) (lf 2105583))) (node (node (lf 5301739535) (lf 10200875032) (lf 5301739535) (lf 5301739535)) (node (lf 1581247) (lf 123157516910646) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1044956066809110620) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 909834884653596740) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 918820090991149084) (lf 18143619751945) (lf 18143619751945)) (node (lf 8634058124478226456770) (lf 9298167931624653324364) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 8560280116893024223240) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195211)) (node (node (lf 1826971) (lf 837769590141796392) (lf 1826971) (lf 1826971)) (node (lf 133605092909203) (lf 860278797688422412) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 93462246801428) (lf 16712130743) (lf 16712130743)) (lf 3449251))) (node (node (node (lf 9740061028098481635332) (lf 102264245534736) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817425) (lf 1135020364117164076) (lf 16174817425) (lf 16174817425)) (node (lf 139103322218701) (lf 122610311200824) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658034785) (lf 7785087026) (lf 8658034785) (lf 8658034785))) (node (node (lf 9731956877) (lf 7527055291976643887128) (lf 9731956877) (lf 9731956877)) (node (lf 1630403) (lf 119859250413626) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7453115184498247565320) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 8707908148962381332554) (lf 3326247) (lf 3326247))) (node (node (lf 972865490711134344) (lf 7527109337371195686940) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13758980293) (lf 9298276019115222040654) (lf 13758980293) (lf 13758980293)) (node (lf 7584210991) (lf 8117315066942334484492) (lf 7584210991) (lf 7584210991)) (lf 3490135)) (node (node (lf 6509830161) (lf 918839882200645672) (lf 6509830161) (lf 6509830161)) (node (lf 119311441748119) (lf 1044912086343999500) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 7785086996) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5756068777307456864272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 16107044904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564384921) (lf 129749620613140) (lf 14564384921) (lf 14564384921)) (node (lf 16846119099) (lf 972868784883122214) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624369291) (lf 9150548910053085855760) (lf 13624369291) (lf 13624369291)) (node (lf 31339772715033) (lf 9150449847353957941294) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095537184) (lf 945864779774967878) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3252619) (lf 945863679390810168) (lf 3252619) (lf 3252619))) (node (node (lf 15944596496403) (lf 9298023787849274884120) (lf 15944596496403) (lf 15944596496403)) (node (lf 8486466157489704943750) (lf 136352327729216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 7453250292487068925960) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522871)) (node (node (lf 51129505521677) (lf 9298086840443081441308) (lf 51129505521677) (lf 51129505521677)) (node (lf 16040714443) (lf 9298240000213807661152) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 76973599031308) (lf 16175177961) (lf 16175177961)) (lf 3195235))) (node (node (node (lf 9463472261) (lf 8855139796094808195088) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 864791188308672556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003407855819) (lf 1004421475300212774) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 8707908129171172032550) (lf 1056891) (lf 1056891))) (node (node (lf 112710479093899) (lf 8043483061248158040088) (lf 112710479093899) (lf 112710479093899)) (node (lf 16980123835) (lf 9298239972726016966702) (lf 16980123835) (lf 16980123835)) (node (lf 1892581) (lf 1044957722653294666) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 1062968266563715128) (lf 3326221) (lf 3326221))) (node (node (lf 10268893319) (lf 136349643374616) (lf 10268893319) (lf 10268893319)) (node (lf 1044953874094915720) (lf 119860458373196) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846250155) (lf 74774575775752) (lf 16846250155) (lf 16846250155)) (lf 3195205)) (node (node (lf 188431) (lf 112155286667304) (lf 188431) (lf 188431)) (node (lf 1843345) (lf 882780300131205128) (lf 1843345) (lf 1843345)) (node (lf 1675405039932162148) (lf 8560262104693537964044) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3441009))) (node (node (node (lf 13355786375) (lf 864770297587662864) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 927853678659469356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 68725987057693) (lf 122608834625586) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 882798993238163498) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 1134990677302902808) (lf 11745239183) (lf 11745239183)) (node (lf 1581121) (lf 8855446061760190873654) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 122610311397468) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 8560280149878373056580) (lf 3391773) (lf 3391773))) (node (node (lf 48932092911641) (lf 1080949679992406044) (lf 48932092911641) (lf 48932092911641)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639757) (lf 76969572204556) (lf 139104127639757) (lf 139104127639757)) (lf 3359055)) (node (node (lf 1564815) (lf 12214255656) (lf 1564815) (lf 1564815)) (node (lf 1089990970752647314) (lf 76972189745164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 93466273333268) (lf 16577781943) (lf 16577781943)) (lf 3219847))) (node (node (node (lf 10268844169) (lf 112159850332176) (lf 10268844169) (lf 10268844169)) (node (lf 131954281660560) (lf 16107044908) (lf 131954281660560) (lf 131954281660560)) (node (lf 1008927827197264028) (lf 891820484734795844) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8657838145) (lf 972885277557686322) (lf 8657838145) (lf 8657838145))) (node (node (lf 9731940489) (lf 7527091320773662916632) (lf 9731940489) (lf 9731940489)) (node (lf 1459221259950268482) (lf 9150593969139103825978) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16577781959) (lf 8707493781512778776584) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 1062968267100749912) (lf 3244331) (lf 3244331))) (node (node (lf 3959644179) (lf 8265006121918684200988) (lf 3959644179) (lf 3959644179)) (node (lf 121509793849541) (lf 136353804124246) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 8560054939110678544396) (lf 16175194343) (lf 16175194343)) (lf 3277145)) (node (node (lf 15100813469) (lf 1080969471201902632) (lf 15100813469) (lf 15100813469)) (node (lf 135804116066455) (lf 76973599350796) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200477928) (lf 107759924707348) (lf 140754200477928) (lf 140754200477928)) (lf 83567380365336)))) (node (node (node (node (lf 1597573) (lf 7084234350616960499728) (lf 1597573) (lf 1597573)) (node (lf 126456052433063) (lf 1135024762163740712) (lf 126456052433063) (lf 126456052433063)) (node (lf 136904298930329) (lf 7785406484) (lf 136904298930329) (lf 136904298930329)) (node (lf 70926889558125) (lf 972868784883171366) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944059559947) (lf 9150593946049359642640) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023593) (lf 9150503890549486485550) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304993) (lf 990900776048754758) (lf 15101304993) (lf 15101304993)) (node (lf 3318163) (lf 1062957271447273528) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891927830546) (lf 8265060162915189489688) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1908935) (lf 8855446067257749012544) (lf 1908935) (lf 1908935)) (node (lf 7315742763) (lf 74770549194760) (lf 7315742763) (lf 7315742763)) (lf 3440955)) (node (node (lf 10478164980977407000588) (lf 131951865233436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15101190349) (lf 122606687084582) (lf 15101190349) (lf 15101190349)) (node (lf 1990771) (lf 8560172032700990390284) (lf 1990771) (lf 1990771)) (lf 3178857))) (node (node (node (lf 1613957) (lf 819734300642836496) (lf 1613957) (lf 1613957)) (node (lf 102266259726474) (lf 1080963973643681836) (lf 102266259726474) (lf 102266259726474)) (node (lf 9224371956933029675162) (lf 122606687518758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 909820588183666730) (lf 1007735) (lf 1007735))) (node (node (lf 918813498284261508) (lf 9297861658262689251352) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2072769) (lf 105565330604086) (lf 2072769) (lf 2072769)) (node (lf 1925351) (lf 1004421478253002834) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 120954064437304) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 9150593950447406153752) (lf 14429642899) (lf 14429642899)) (node (lf 50033081278475) (lf 138552156323916) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 8560172030501967134728) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 1319067) (lf 131948911886376) (lf 1319067) (lf 1319067)) (node (lf 63228026216531) (lf 1004421473286946824) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 8707854071681992327180) (lf 8121147507) (lf 8121147507)) (lf 3539313))) (node (node (node (lf 13356032135) (lf 963849490866208784) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 1080976068271767596) (lf 11745452175) (lf 11745452175)) (node (lf 12839492374438441861148) (lf 12818743346) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023615) (lf 1044928579823796266) (lf 2023615) (lf 2023615))) (node (node (lf 1187857) (lf 918817891967926296) (lf 1187857) (lf 1187857)) (node (lf 1441222253865320480) (lf 9298276005921082507318) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876165) (lf 127558315049064) (lf 1876165) (lf 1876165)) (node (lf 3359007) (lf 1044942873474957380) (lf 3359007) (lf 3359007))) (node (node (lf 84628054252200188107210760) (lf 10469343260) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 42336231399437) (lf 138552290541646) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152652) (lf 990868890009632780) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539279)) (node (node (lf 2214830105) (lf 1135007169977434152) (lf 2214830105) (lf 2214830105)) (node (lf 65426915254343) (lf 891789698409218060) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 7785037844) (lf 66528440393833) (lf 66528440393833)) (lf 3441021))) (node (node (node (lf 2885787659) (lf 7896134284241535614992) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 1117010363385823276) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 945863680263340100) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 107759924707378) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319057) (lf 9150404799263056248856) (lf 1319057) (lf 1319057)) (node (lf 11953940561512599404548) (lf 112163071557696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243881) (lf 74770548949000) (lf 62129454243881) (lf 62129454243881)) (lf 3457325)) (node (node (lf 14698127515) (lf 112160655638556) (lf 14698127515) (lf 14698127515)) (node (lf 13758931085) (lf 136354072559706) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 990868890009878540) (lf 16040714415) (lf 16040714415)) (lf 3178845)) (node (node (lf 12953329809) (lf 13690830888) (lf 12953329809) (lf 12953329809)) (node (lf 9076798002144061472918) (lf 122606955347988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200363224) (lf 115456506216468) (lf 140754200363224) (lf 140754200363224)) (lf 2953117731)))) (node (node (node (node (lf 873778601320824964) (lf 8264825971336519286800) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31338833174537) (lf 1117024657037197352) (lf 31338833174537) (lf 31338833174537)) (node (lf 51133398278219) (lf 122606686978086) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227553884) (lf 8117450189224807006246) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 24740957921293) (lf 9298275985030361579536) (lf 24740957921293) (lf 24740957921293)) (node (lf 11511308769138242289688) (lf 119858445107246) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 876645) (lf 1062958370959122502) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 1062958370958917688) (lf 3211529) (lf 3211529))) (node (node (lf 1677910035) (lf 113259898847256) (lf 1677910035) (lf 1677910035)) (node (lf 1908933) (lf 9298239982621621616704) (lf 1908933) (lf 1908933)) (node (lf 7181262891) (lf 1062924286098292744) (lf 7181262891) (lf 7181262891)) (lf 3375425)) (node (node (lf 10805813389) (lf 9298167905236374257692) (lf 10805813389) (lf 10805813389)) (node (lf 1695889) (lf 122610042732607) (lf 1695889) (lf 1695889)) (node (lf 8255332403) (lf 8707754992490189996044) (lf 8255332403) (lf 8255332403)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 927820693310341136) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 12482723884) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555817037) (lf 972870984376451114) (lf 53332555817037) (lf 53332555817037)) (node (lf 909375) (lf 909820588183715882) (lf 909375) (lf 909375))) (node (node (lf 1171471) (lf 837753097467265048) (lf 1171471) (lf 1171471)) (node (lf 532543) (lf 112162400469046) (lf 532543) (lf 532543)) (node (lf 1089999768121016514) (lf 990910671653404760) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3277077) (lf 7969903274725300846660) (lf 3277077) (lf 3277077))) (node (node (lf 7896026202252887867526) (lf 9298275989428408090648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99740291233316286277107722) (lf 9298122895628379537484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 8707773004689676255240) (lf 68727060930637) (lf 68727060930637)) (lf 3260743)) (node (node (lf 1826977) (lf 927837185984806952) (lf 1826977) (lf 1826977)) (node (lf 12470512453668972421186) (lf 1062924286098661384) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 1062926485658894348) (lf 7986667575) (lf 7986667575)) (lf 3309941))) (node (node (node (lf 22541129293829) (lf 95667175669776) (lf 22541129293829) (lf 22541129293829)) (node (lf 96218744414351) (lf 981897974504865836) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103322218715) (lf 122608834625592) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 118753161838642) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224988445433233416) (lf 1008889885857513496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 581699) (lf 8855355991966666555450) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 6272523563778688778248) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 8560262138778398425162) (lf 3490079) (lf 3490079))) (node (node (lf 87971199107208) (lf 7084369465202851627036) (lf 87971199107208) (lf 87971199107208)) (node (lf 59929625468997) (lf 9150593980134220103758) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 747674507715854348) (lf 1957999) (lf 1957999)) (lf 3293523)) (node (node (lf 2214797329) (lf 1008908577555300392) (lf 2214797329) (lf 2214797329)) (node (lf 103367511432038939215151174) (lf 972854491702034444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305946681) (lf 118753161838612) (lf 66528305946681) (lf 66528305946681)) (lf 3359103))) (node (node (node (lf 5033517067) (lf 117657408552976) (lf 5033517067) (lf 5033517067)) (node (lf 135801968320663) (lf 1135030259721961516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 1004423676336767044) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 1062968266563715122) (lf 17248952513) (lf 17248952513))) (node (node (lf 3422724115) (lf 102264782405656) (lf 3422724115) (lf 3422724115)) (node (lf 47834057990151) (lf 9298077853035035983936) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 74774575480840) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440943)) (node (node (lf 14698111115) (lf 9150503880653881835548) (lf 14698111115) (lf 14698111115)) (node (lf 130306960629957) (lf 138553498501216) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577380161132323242088) (lf 882782497342423052) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375457)) (node (node (lf 319523) (lf 1117004865827602472) (lf 319523) (lf 319523)) (node (lf 53332287348761) (lf 122608700391444) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 1062977062656868372) (lf 8389615675) (lf 8389615675)) (lf 360483))))) (node (node (node (node (node (lf 155655) (lf 16107044899) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 14362001448) (lf 1368103) (lf 1368103)) (node (lf 15101272279) (lf 120952655151124) (lf 15101272279) (lf 15101272279)) (node (lf 16980599003) (lf 8560054953404329705510) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558569) (lf 8855274920576303972398) (lf 35737953558569) (lf 35737953558569)) (node (lf 70925010313249) (lf 107759924928580) (lf 70925010313249) (lf 70925010313249)) (node (lf 3195139) (lf 129750157590578) (lf 3195139) (lf 3195139))) (node (node (lf 82814444134824463330082835) (lf 8265006119719660945432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 14430101703) (lf 119859653066816) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 8117315064743311228936) (lf 16712016103) (lf 16712016103)) (lf 3326259)) (node (node (lf 51129237069845) (lf 8265069172313467502620) (lf 51129237069845) (lf 51129237069845)) (node (lf 12322920488879339945998) (lf 9298167937122211463254) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 990868890009927692) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 7600761199080276983824) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 11677319212) (lf 1400875) (lf 1400875)) (node (lf 138003542139091) (lf 1004411579695415334) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 972868786762481702) (lf 17249050845) (lf 17249050845))) (node (node (lf 81000833945388945089052676) (lf 7526974227183351070744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16845856939) (lf 8855446057362144362542) (lf 16845856939) (lf 16845856939)) (node (lf 876579) (lf 990902975072010314) (lf 876579) (lf 876579)) (node (lf 3244301) (lf 972892974139195448) (lf 3244301) (lf 3244301))) (node (node (lf 5838659603) (lf 119856968712216) (lf 5838659603) (lf 5838659603)) (node (lf 1908953) (lf 8855365009061525962828) (lf 1908953) (lf 1908953)) (node (lf 16040943819) (lf 990866690986672136) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 778273) (lf 100059182366760) (lf 778273) (lf 778273)) (node (lf 15101173905) (lf 860278797419986952) (lf 15101173905) (lf 15101173905)) (node (lf 68727597867109) (lf 8707773006888699510796) (lf 68727597867109) (lf 68727597867109)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 1116971880478474256) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 1080969471201902636) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 107756703440946) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 93466273447978) (lf 2105567) (lf 2105567))) (node (node (lf 5301723147) (lf 1008889885857480728) (lf 5301723147) (lf 5301723147)) (node (lf 1564859) (lf 131953610063926) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1044957723861254236) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 8117540277710028996676) (lf 3490073) (lf 3490073))) (node (node (lf 31337759285257) (lf 927827290380107804) (lf 31337759285257) (lf 31337759285257)) (node (lf 8043708269824413548682) (lf 9150666036628746534988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630630956) (lf 8707854069482969071624) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244363)) (node (node (lf 1237135) (lf 864791188308672552) (lf 1237135) (lf 1237135)) (node (lf 1089990970954113218) (lf 1004393985764278284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 909820588183601172) (lf 16577880279) (lf 16577880279)) (lf 3506553))) (node (node (node (lf 9740061028098951421956) (lf 7527136352371890192400) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12886327440) (lf 14362001452) (lf 12886327440) (lf 12886327440)) (node (lf 139103322218653) (lf 129749620351032) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 891820483057057842) (lf 8658034753) (lf 8658034753))) (node (node (lf 1187983) (lf 95667712540696) (lf 1187983) (lf 1187983)) (node (lf 1663171) (lf 123157785346106) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7969624018563054534664) (lf 15638257863) (lf 15638257863)) (node (lf 3424553) (lf 1062960570519355466) (lf 3424553) (lf 3424553))) (node (node (lf 118757994471560) (lf 102265050841116) (lf 118757994471560) (lf 118757994471560)) (node (lf 14832738507) (lf 119861129461846) (lf 14832738507) (lf 14832738507)) (node (lf 7449927727) (lf 8560036924712169029644) (lf 7449927727) (lf 7449927727)) (lf 3539287)) (node (node (lf 6510092321) (lf 927847081589604392) (lf 6510092321) (lf 6510092321)) (node (lf 135804250415255) (lf 1044957718492545036) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 909834881834975252) (lf 136905775456473) (lf 136905775456473)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 684626310882066448) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 16643981352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 136903762043033) (lf 129757338238996) (lf 136903762043033) (lf 136903762043033)) (node (lf 9298289549712696230074) (lf 91267250143270) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624500363) (lf 9298122862643030704144) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 7600977388355065577518) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 1004418178912763974) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 972885277557686328) (lf 3260675) (lf 3260675))) (node (node (lf 15944596496389) (lf 7600977376260437671960) (lf 15944596496389) (lf 15944596496389)) (node (lf 1630405) (lf 138551351017536) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 7969759126551875895304) (lf 1925227) (lf 1925227)) (lf 3326265)) (node (node (lf 51129237020685) (lf 117658213859356) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893197967) (lf 9298276029010826690656) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 7453367388276404027404) (lf 1974509) (lf 1974509)) (lf 3228003))) (node (node (node (lf 1122437) (lf 9150287701274697891856) (lf 1122437) (lf 1122437)) (node (lf 90068884532266470469812234) (lf 918834384642424876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407855771) (lf 1004423674323501094) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 1062940779310055462) (lf 1056887) (lf 1056887))) (node (node (lf 112710479126669) (lf 8264843990133075312664) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532061) (lf 8264979114614571089974) (lf 1532061) (lf 1532061)) (node (lf 1925349) (lf 1062972121162809418) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 118755041148984) (lf 3375377) (lf 3375377))) (node (node (lf 12282175639) (lf 138548666662936) (lf 12282175639) (lf 12282175639)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 7453367386077380771848) (lf 15772246187) (lf 15772246187)) (lf 3227973)) (node (node (lf 516111) (lf 113254932512808) (lf 516111) (lf 516111)) (node (lf 1974417) (lf 1004411577682149384) (lf 1974417) (lf 1974417)) (node (lf 1675407238955417700) (lf 8707836057283482812428) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 918813493921415184) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 13690830892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718491165) (lf 122610042732594) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 909820591002435626) (lf 2056415) (lf 2056415))) (node (node (lf 11745222795) (lf 819738698689380376) (lf 11745222795) (lf 11745222795)) (node (lf 1441187619047669792) (lf 9150593966940080570422) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1908965) (lf 1062977062656868447) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 8707854102468317904964) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846089) (lf 1116978477548240924) (lf 48932092846089) (lf 48932092846089)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 882782497342128140) (lf 139104396091597) (lf 139104396091597)) (lf 3440975)) (node (node (lf 1826959) (lf 1008906378532012072) (lf 1826959) (lf 1826959)) (node (lf 8929206034056095482002) (lf 122604942196748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 3758506004) (lf 16577650871) (lf 16577650871)) (lf 3375485))) (node (node (node (lf 684626317392527492) (lf 7896125277042280857616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16107700368) (lf 16643981356) (lf 16107700368) (lf 16107700368)) (node (lf 1135030266232520860) (lf 1004411581708681284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 990899676335603762) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805715085) (lf 7600878297068635340824) (lf 10805715085) (lf 10805715085)) (node (lf 1459208065340948484) (lf 9298167921729048674362) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16577781927) (lf 630578722407284744) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 8707908158857985982556) (lf 3309867) (lf 3309867))) (node (node (lf 6107389979) (lf 9150449837458353291292) (lf 6107389979) (lf 6107389979)) (node (lf 130305886871693) (lf 138552827412566) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194319) (lf 76969572450316) (lf 16175194319) (lf 16175194319)) (lf 3440987)) (node (node (lf 10805780625) (lf 1116998268757737512) (lf 10805780625) (lf 10805780625)) (node (lf 9076798002144061571270) (lf 122604942688268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477912) (lf 108859436351508) (lf 140754200477912) (lf 140754200477912)) (lf 10200834072)))) (node (node (node (node (lf 1138823) (lf 7526956208386795044880) (lf 1138823) (lf 1138823)) (node (lf 126455515504774) (lf 1080987063388209192) (lf 126455515504774) (lf 126455515504774)) (node (lf 16711884953) (lf 14966226964) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 1062940778772758566) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 42332338626571) (lf 9298167898639304491024) (lf 42332338626571) (lf 42332338626571)) (node (lf 66524816023577) (lf 113261375242286) (lf 66524816023577) (lf 66524816023577)) (node (lf 17248821465) (lf 1004423676470984774) (lf 17248821465) (lf 17248821465)) (node (lf 3326211) (lf 107759924707384) (lf 3326211) (lf 3326211))) (node (node (lf 1243006692703223812) (lf 8855355973274968883224) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1630345) (lf 9150593972437638709312) (lf 1630345) (lf 1630345)) (node (lf 7449960523) (lf 882780298319118344) (lf 7449960523) (lf 7449960523)) (lf 3506491)) (node (node (lf 10478164982626875768844) (lf 136349911810076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16174932173) (lf 122608834625599) (lf 16174932173) (lf 16174932173)) (node (lf 8255348851) (lf 8707745985290935238668) (lf 8255348851) (lf 8255348851)) (lf 3211625))) (node (node (node (lf 1105927) (lf 837748699420753936) (lf 1105927) (lf 1105927)) (node (lf 128655344124075) (lf 1116992771199516716) (lf 128655344124075) (lf 128655344124075)) (node (lf 9224371956933029609626) (lf 93462716678186) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 1044928579018047530) (lf 1007727) (lf 1007727))) (node (node (lf 918820095555379338) (lf 83565836828696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16980123805) (lf 8265006136212335362102) (lf 16980123805) (lf 16980123805)) (node (lf 1990887) (lf 1044950569250971730) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 1062977062656868408) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 9298167903037351002136) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385855918146) (lf 8265105227498765598796) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712109) (lf 8707745983091911983112) (lf 62129722712109) (lf 62129722712109)) (lf 3162439)) (node (node (lf 1319063) (lf 136347495268392) (lf 1319063) (lf 1319063)) (node (lf 50033618214931) (lf 990866691188293640) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 990868891620835340) (lf 8121147479) (lf 8121147479)) (lf 3178869))) (node (node (node (lf 7305658333200028598407) (lf 1008885487811002384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 1117004865827602476) (lf 16040452267) (lf 16040452267)) (node (lf 12839492372788972978204) (lf 14966226994) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1958111) (lf 107756703383602) (lf 1958111) (lf 1958111))) (node (node (lf 9346855575561) (lf 927825091356885016) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581217) (lf 7527136375461634375738) (lf 1581217) (lf 1581217)) (node (lf 1892455) (lf 129750157590623) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 1062957271984472132) (lf 3408159) (lf 3408159))) (node (node (lf 84628054252200188107194376) (lf 1116978477548273692) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 59929625469003) (lf 8265105228598277226574) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416012) (lf 1044912086343385100) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3162451)) (node (node (lf 2214830097) (lf 864793387331960872) (lf 2214830097) (lf 2214830097)) (node (lf 48934106488855) (lf 1004411577950584844) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621122665) (lf 107756703383572) (lf 70926621122665) (lf 70926621122665)) (lf 3473789))) (node (node (node (lf 5033271307) (lf 8265069165716397735952) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 1008926169741606956) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 972885278027612228) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 108859436351538) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 9297978751853001097240) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 7896125303430559924288) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 882780298318872584) (lf 66527500754985) (lf 66527500754985)) (lf 3522861)) (node (node (lf 12550627475) (lf 7896125283639350624284) (lf 12550627475) (lf 12550627475)) (node (lf 15906611405) (lf 138553095848026) (lf 15906611405) (lf 15906611405)) (node (lf 1974385) (lf 1044912086343630860) (lf 1974385) (lf 1974385)) (lf 3244381)) (node (node (lf 15100813457) (lf 981896874993221672) (lf 15100813457) (lf 15100813457)) (node (lf 9076798001593970114710) (lf 14965686292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1062968266563715092) (lf 2056315) (lf 2056315)) (lf 4496654376)))) (node (node (node (node (lf 1089541) (lf 9150269686876188377104) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1135039055815114792) (lf 57728185999399) (lf 57728185999399)) (node (lf 67626206978123) (lf 105014500982822) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025498824900700) (lf 8560172046994641551398) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 42333143965709) (lf 702645107438092312) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 123156980039726) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 108859436556358) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 972888576092618808) (lf 3227913) (lf 3227913))) (node (node (lf 1677910023) (lf 8265069170114444247064) (lf 1677910023) (lf 1677910023)) (node (lf 1613961) (lf 9298276011418640646208) (lf 1613961) (lf 1613961)) (node (lf 16040960235) (lf 74774575726600) (lf 16040960235) (lf 16040960235)) (lf 3408193)) (node (node (lf 14832345229) (lf 9150666010240467468316) (lf 14832345229) (lf 14832345229)) (node (lf 1843405) (lf 127558314950719) (lf 1843405) (lf 1843405)) (node (lf 7718199347) (lf 891789699818504204) (lf 7718199347) (lf 7718199347)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 9664004112) (lf 4764803079) (lf 4764803079)) (node (lf 164929764409356) (lf 918839882200645676) (lf 164929764409356) (lf 164929764409356)) (node (lf 68725987057755) (lf 1004423674591936554) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 972870983906426922) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973579) (lf 864774695634141208) (lf 1140973579) (lf 1140973579)) (node (lf 516155) (lf 9150503894947532996662) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1044957723592818776) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8117477227315245695044) (lf 3293461) (lf 3293461))) (node (node (lf 1253401) (lf 85764860084252) (lf 1253401) (lf 1253401)) (node (lf 99740291233317385788735498) (lf 8265123241897275113548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 8560262102494514708488) (lf 68727060930605) (lf 68727060930605)) (lf 3293511)) (node (node (lf 1269911) (lf 11677319208) (lf 1269911) (lf 1269911)) (node (lf 12470512451469747699730) (lf 74774576095240) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 91263223513108) (lf 16712130803) (lf 16712130803)) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 7084369458605781860368) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 1008919572671741996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890977949) (lf 122609640030264) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 120952453529650) (lf 8658067553) (lf 8658067553))) (node (node (lf 1224996691971784716) (lf 1080947480969183256) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 614467) (lf 113262180548666) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 630578717978099720) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 8707836091368343273546) (lf 3522847) (lf 3522847))) (node (node (lf 972865490711134344) (lf 7527091322972686172188) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 51132458639373) (lf 9298167932724164952142) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211051) (lf 7231871351402665394188) (lf 7584211051) (lf 7584211051)) (lf 3342675)) (node (node (lf 4362346521) (lf 1080966172666970152) (lf 4362346521) (lf 4362346521)) (node (lf 103367511432038939215151126) (lf 1004421473555382284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 120952453529620) (lf 66527500640313) (lf 66527500640313)) (lf 3383707))) (node (node (node (lf 9597722763) (lf 119856431841296) (lf 9597722763) (lf 9597722763)) (node (lf 104465886920854) (lf 1117024657037197356) (lf 104465886920854) (lf 104465886920854)) (node (lf 1827035) (lf 1044942872669577284) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 118755041148978) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570207763) (lf 8264979098121896673304) (lf 5570207763) (lf 5570207763)) (node (lf 12027736550504854511682) (lf 113262583201856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282160193960349040680) (lf 6272640657369000624136) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506479)) (node (node (lf 14698373275) (lf 9298077833243826683932) (lf 14698373275) (lf 14698373275)) (node (lf 130306960629901) (lf 136355548954736) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161132323242088) (lf 891789696731381772) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225)) (node (node (lf 352291) (lf 1135019264605519912) (lf 352291) (lf 352291)) (node (lf 66526426882073) (lf 122608834625556) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332443) (lf 127551134302228) (lf 8255332443) (lf 8255332443)) (lf 548908))))))
set_option maxRecDepth 524288 in
private def p25051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11d42b183890b0a3cb43a640bb8c0a180c25e40b7816e004405d4e998356037a401c5650b091e7e2b2820904a11e5e33786590c0614ac25e4785899a148c2aa474388ea079c779848f0dc31c9434ec7870f091a36267868980620812342c0fd023113d6149828d1561115e2708045060902e63e6869c806f00dc2678eaa80e303c405a4037806e34947a184571d3e0b7c25f84d509a63a3c756835305e21cac39686850d121b843c5869d0f2e01c405c868d1c2a1d0c3cf8e9909ba13d23cfc4b3095a015477c47439ee63aba346c1fd09be088401e820d00c63db427f45f580aa0cb205cc0371a4a13547478f4308ae3a7c16f84bf09a63ab41a982f10e561a143c58eaf095a318472e8f550402166c7b884dd09be3a647818e1480e300dc6928f4308ae3a7c16f84d31d5a135474783530a2612fc178872b0d0a1d0c05c807106760e0c19e841b0036005c3ab84f3096612c4256832d061a3a9c25f80371a4a3d0c22b8e9f05be135474784d31d5a144c1a982f10e561a143a18071067a106c00d8eaf096612c47a640b9806e349426a8e8f1e86115c74f82df097e134c756835305e21cbc346879f0e5a1a243cb872b0d0a1e2c28984f30be23abc7a880b90bea151427d88031ee63dc22facf5309fa14fc52b45f18bea190c2f84f538b4a13d67ba8f70817300dc6928f510442385426a8e8f1e86115c74f82df097e134c756835305e21cbc346879f0a263abc25684dd09ea3a642a2854900aa185c10b8ea904a638fc7a98d850062067c05c4f51806e13546928f4308ae3a7c2698ead1d1e0d4c4fa4f43804a3d9222bcf51096612bc22b82db05ba3a3c74c836507160d2239bc6710c55115e7b28f51006e349425984af1eb61cac342873708ae3d7c1a644579e863d6c397868d0eee3d5c6ee8369069e106c7548eaf1d5a185c22b818f06d636127aec7610fbe1b0a7abcf51006e34947ad872b0d0a1cdc25984af1ec13d0e7578f5b0e561a143ab8f571e8637727abcf51096612bc7ae4f51806e349425f80851b0a008426a8e8f05b60bcc7a8872b0d0a1e2c39b80371a4a135474782db011e38fc75785151cba3d7c7ab4f778c2e0d8c2a54f639e4e1caa01bceaf1ee63d4401b84bf09aa3a3c16d8f6305da1cac342878b1eee3a7c0478e3f03fe145425584dd062e3a627bbc51309aa3a3c16d84bf0f160c5c74c84dd09563dd61008e5c9d4f0f341e884d51d1e0b6c75383bf020a39727b8c2df0a2612aa348c6170b5d0a7e1aa8e9e81db00b47b84037806e134c75684d51d1e12fc0768d8506c200a4348829f0eb70b6c17a429f89aa3a3c2698ead06c212cc017801d01ee3abc25f84af0e561cbc342868d0e021e7c72e82010b3609cc14f823b1c7e1ba628a823d0a911a4601b84b3005e15dc079806f04de3c140f8816081db00dc259802f01da02cc0378f0501d307a40b04037806e1354747802b1bb900de2578c6118c61ba471f80371b0a08ec0248047001e03a415281d0806f012c70a84d51d1e134c756804d1d32137416e8037097e0d84178872b0d0a1cdc1818383097e134c756836105e207f475784b3095e3dd425285131d3e0d34398869109a63ab425f875a9eeb12fc178872b0d0a1e2c2558f738b3639727b8c0ed01693dbe178854b1ed31cbc7b3c7bf0f3d1ba60258e1509aa3a3c2698ead0a2a013474c81fd05ba12fc7b48f671b0a0d8403a82f10e561cbc342868d0dd21a9c3cf822d015215247b6c24501aa3dae2bb826a9ecf0124023800f18c2318c7b340e9833a03a40594f698092011c0078c6118c608f46c28f6781d602cc0ce819903a13d9626a8e8e8eb71d6c6ee4f6386a60d8474f80851b093d861a48f5f87060e2c74c84dd007e0c0a7aec36706953d6e25f82f28eb71d6c3dd8f430b5e185c7544f598d221eec2d74f57840212fc25984ad18c2166c25584dd09be3a6470a8055061a08647aac5cf02760a0a7a9c23d1ea3134c7564f4f8e861f2c3954f4d8b320f3475342ed85b60bb27a5c4cb00560bd27a4c0ff02313d1e2e7813b07e53d160ed81b3091a1b543ef877c9e87106c2128ea705c2166407f83c08d7b1e9c35e4f41824616dc0aa85e50f8f1b1c3c387c69e7f181c21a4f3d810602ca79dc5e70bd2196279cc2e70a5e023c1a44f31800a000c7984f378e021f2c3db4f219e421b8279ac4830aea0e42799c7950a013cc62cd82708dcb04bc0ae46998d321b92797c6e30e7f1dec39f4f2d8fbe1ea2795c7cb0e853ca617182f69e4f1a1439b4f25800a000426f820c9e471cdc790c7cb0f293c7e3e586e89e3b04c40e8470f8d321c3a78dc6910eb53c661be82f69e2f140478ac6890f2d1c0e34887028e731a2439c4f13899e0812788c2e306ea0bda787c7430f961e723a5c65d0b091a5634a874a9e1b1f2c37046ed8f7e1bb2785c4df0a013c260f0847500be123c783c0e30d671e0c2adc7b10d6504e609a81390039155e2ad84af0aad04ce09b813300393c16096812b00393c0e02a8218835f06bc0d585fd05461874780c7110fbe1f3a77fc2bd05a93bf604e80da84bb097411a4efb910a22041fd887c9df30e4c1864ef79dee3a441aa8ea09def0d641af8e8a967724645a183fd16753bd677a8ea506c23a2a77ac35b06aa3a52177c2db05dd3ba677a8daf06be3ba277ac36106ba36aa779c1e705a5) (q (ReplayFast.packedGroup 6 0x3de2178c2db05e11f861738f608fbf0ffc7a047dd80463d923e9c65d1efd1a4626386908fa3131c7bb4743857a1d0a3e6c1d71df91f2e1ad8f948f8b0d847c947bf804a369a3ddc2c31f451ec647588f48f0f0af47be42f585b60bd23bdc2db1eb51dc60158f8c8d0b00ac342424f8586093a117c1ff045d08b60ff822c867f0b7c19f448f88ea123a17fc2dd05fd0c1616e830484f70b0413d420f83fa083a106c1fd04190946161825086770b7c19d424d85860932139c20104e50b4e15e82d285a30af416842cf857a0b3a394c2e51df10efe17083be86030b74180430385ba0c0a1dec2e107790e1e23d83868dab1ca436a47278e521c9a38cc7290e311c36394870c8def1ca437b46c98e521b2235bc7290d6d06ce3c381b28da31e1c36847538f0e1d4a38dc7870ee11ad63c386b48d8f1e1c363400d8e360032356c71b0d591a8e38d86a28e0f1c6c38346938ef61a4a355c77b0d551d763bd875c8f5f1ec43d747518f621d4237ac7b10de9041e3e281068ec71f143b147a78fa61f42389c7d30e251bce3e986f28f171f7c3c546978fbe1a5a3b0c7df0ec11d363ef874c8e231f7c38847a58f4e1eea3bcc7a70ef11db63d3876c8eef1efc3bb47478f7e1d1a353c7bf0d4d15ae3e6856a8ed71f343b546dd8f961b72341c7cb0d051d5e3e587568c7f1f9c31f47918fc218fa3c7c7e50c7d1e363f1863e8f171f7431f456b8f4a15aa255c78f09551b7e3c684aa8dbb1e2c25546db8f2212aa0d9c6dd03651b6636d81b28dab1b7c0d946b98db206ca34bc6d50365041e35c8106801b1a5c00646938d260032347c68f00191a2e345800c8d0f1a1c00646838d060032150c2bf05410a8e15f82a2884711dc211442188ee10821eec47907b90f7e23c83de87c311e41f0438988f60e2219cc2df06710cf616f833c866f0b7c19b43c185c20f02246c4750919122623a8488891711d42454f1985c63c627eac1e71fa93cfe23f8f3e8f2711f43c942f785c60bda7fbc1e51ef53bce3368ef29e9b0b9c7a64f4b85b63d2a22bc2dd08ad097e165825e8723120c1c8443188fe10c21a6c2e706990d1e1738346868b0b9c1a2428185920a02142c2c905090f1e17483c685530b1c154425d810e09721e7c2e9079d0f2617483c887ef12041fb43f589020fd21f9c48107e509fe164827e85070b24141430d85ca0c321a4c2e706910d2e173834a879b0ba41e643ef89020fba1f8c48107e1126623e8498887311fc21c443588fe10d2219c47f086510de23f843681a30b940684ff589a61a227d6c2e91f593d1e2408f469eab0b247aa4ff381fa09c47ba81189fe31e04362c7c50d893fbe781821909d20cb27f6c267075e09a27abc4f11ead1b5e36b81b29fd712b426784b3042d3fa601582f29fcf3e2c17946e78f8a1b9a3b2c7870ec91c263e287089fcb3cdc1384fe39fba16b27f0c5ad1fbf0bcc7eec7330f793f6e07e89d29fb31afc3de4f1989a23c622fac1f308260592259c04b0be9034602a84f10619033e06880cf00390bce16d82f2802b005425982049faf0b242e2812f05053f5623a866d09193f4e0178faf095a08127e8c4e91e26003c10c4fcf83b23f360b481909f97076c3c481910da71ca43694fbb83ce3eea248c47509213f26164812f04fd271e3c087c38f8a1f0a475c8eb138e22fc14588ba938f0a5c14889c691d70a64147829511d53f1e274850c9f8b134c1024da986a60d846d44f8989aa3e227e1c6430c9618aa4e9c2db0056045c7c582f291eb274c47a4fc18902172c18483f49f7f283c496805f11093ef6196838b06193eee23a866d091a1b8477f4fb9926a286402f88949f6f11f420981f30ce6126255cc1b5037e05724f7c02f009601ba3c9c41303e61262378c51500ea12ac11687930e361bc24e9c9ef05260a244e949ef93de0a3455c490b837a072c0ae42f7806a0bda47ac8f511960a1c4854fb59f563eba7d9c01900dd3ec6240847d08313ebe02582189f5b11fc24083c69f5713bc275865884e308041384fa983d205721e5c2e907953e9e26e803f0a0201947d2c79b0d431dec3504f2d89d2085237ccf2d0df13e8e06182509f4314bc047823a9f3f13142804f9d9df20cb27cdc895013a266a6d1c8b3103e02744704d939b26053c0a48d4c9b2736140a38d529b1f363c6d18d9306a636d26d1cd8f1b460d446cb4da7898a0bca6d1c3571b1f369c6d1835d1b1d3e666858dc5029238fa7cbc64b0c8217ca7cac35906aa3b3a7c9c02905eb132417a47338ef61cca7c8c1b5037e059235fc77b0d7d3e3e14c85ac9f1b0b6c1af818f1e961a147c5c7350d831c6c3604f89806a08127c3c35d06be33b27c2c4b5096e183a7c1c4af0962183a781c4f11e053e062b282c30186093a3d5c7d10fa61eaa16ac65f057a079c16a4f7f8aca14fc2c14f7d8cc20b4a7bdc4750cd2123a7bcc59b01fa045c1388f758e021aea7b9c0bb0cde19627b8c2e5090612041864f6d829e05246eb4f658292045a7b0c25f0112034c1a44b4588ba29c2380c7cb0e01059e0b3853f0a822d120b3ca530a7a29f20b1c163036e059a13cc2c104f10bc601282f100c202e605c872c9ebf0ff44884ef3857a3bca7adc02505e13d5e02a8f5384b6085a7a8c3fd125d3d3604283469e871f7c37c4ea78efe1b363e986cc8c0b04c40b246038cd2) (ReplayFast.packedGroup 6 0x1d6a35fc6c702a5099e1338c1f058e192432a82cb058a30cc87d86bf0e0a30c42f685db15b22a341148c19178b08dc11a8ba7895e004410247058d7e2f145f880271866306c60f81c903760b147c48f13184600bc2658ba702ba3e3c0a388be8d7f2f145f880271866306c60f87050d7d43ee5e28bf1004e306c6198c1f058a1c1435f8f8f13551c1661984cb0e0943e65248289146d1c167c48c2284cf0b2c16280f104cd1afe2cd80fd21f209c438287010d7e1edc08b82970b5943e6145828921f13e3e2cd80fd21f609c438287010d7e1edc7c78116a1f70a3414790f9822e3f642d650f780ea02aa87ac4dd21e700fc18250f189ba3e7a2cfc379016d04162cf8105077d43be2cd85aca1db0b2416590eb8096084a868c3ff21a143a615f85fd0f15411633581e32089439e1e283f68c3b17f430e50e5813e075c0c9506d819641b2871c3611bd142560f280c5212a1242870c03d004a019405c82eea1bf05fc3068434a1bb19dc2f750db8cee07b286cd02905a5435e0b485fd054107b60f68498a0d3079483450d583ca1242869c5bd025209ea868c1230b6e0f7a867c44f0fb543361bd8556a197113450850c98f021e0c3e187af0bca18e42be50c782660a0a862c5630b0542f669581491bc5059e85e816714f1430e2238b7ca18318dc2be4ee385223b8a85fc291024216e413d50bd82ce2e342a18b40a17713ec75b50b9a1723adc2ee8ef0a17317642ef8ebaa16f0ffc5b4500989f6402282ac1e120a942d60f081548bc716dc2f14ee3824242a275fcd8f0f963afc1b08ee2a167100459d410b821604240e84edf9dbe36bc1aa8ecaa163150429e8a80a15f238c29e88de9277150449d50ada15a112422688a6a15b246c22588b49dd33ba476350ab8892112c4cc48b1814622c2854c66503c2100482a50898252422282ec2a320ba3bfa853c2a320bb1c4c38f502783ce409a77cc44f0a7a19740ed905d1df240e23d4c78b0f513a660eb86b50da23a62851c09f2145429606290a383ae1be682e86b301bd1b6633481e50df11abe36c80de8287079423a80e10d5e156c34b878302861242850c03d041d427e296823aa13b076c82e45fb8bf6187284dd0830321426629e87daa12f425c4cd844f1685425e226844912f942561c387518ea21e0a849c7b30b05424609d83f4a11f04c41fa508d818a030c54c508b83ba1be20d7c229035d40e632f9038a11316f413c50878cba075c29f809d1edd421636a8754a007400c07046d38da6064a841c6d10e2d1f6e0b485fd0fb6064a840c6c50d713be63c186371df13df601e84df1ef91a5634a833ca0ff1a4c377507d9e2a1cb283dc0331e3141e6023806e9f7b3ef42465077825e058282fc6b320bd41d68148ef2a0e7077402f80e0a0e33bfc0c9906f8da21c92834c0c501bd1be62b180c51edd047e3b0877d0921047608f811d04e21c0c34741738aca1e7c37c858282e305c40b9801c8db3156c36c4ff18e9a1ea63d4858282af12447f881569f031594061877d0f063d0c2ad87af1f0241a406f47a38d5a1e8a836c569070d41ae2b4824ea0d308f42c150678b361b72832c72520c71a7424846958d2a1b6a830c1d70ace417282fc0c301bd4176226865f091d1eee3c187af0ab61df47a180c30aca200c3dd822101c1416e0b485fd05453c762408f1ca0b31d4c3c74f9583ce3e5282bd00f0b0541562488ff102a9410e3359042a0a71acc24850519e861aba827c1c702b941360658388a0971adc06f5049889a23d2805c1d9089a3e5247ac1db013a3fdc8058783035616ee2ad80de8acf17f40b482bf089a197c0ed84750efa1dfc38886cd0f4e0a8c15081910326187430d88f500ea14542cd80fd013e15243ce8f1f0e021b7411682710b76159c3c55047825e0a0a80fc563203d411677f902901bd410e8189041a026160a36bc6cd0dad1f6e30e86d38da61f6a0b7c16f0c020a8a367c1930d9e037a81fc12f050940f60258216a077197c224854320733f842475037a0523bfa81ac12302a940ce3308efea04b05d421b5023874609ba805c1db20451f4e81283868f9f17f43e98565045218c63d48f430e22402c12741af8bfa18740d787cf1e86093a2c3c17f0c1a10da2c0c5870c621602818c1d9205940be1d6826ea05b19ac77f502b8c3a18dc2c150298d6a1c9211fc1e70cda3bfc38f86f3047e09041b18f94a04f19b477f5025865e0e02811cff71d4e064a810c69d0dfd3e563368f94a03f03141c3501d8f5e161280dc169032540661768fdd0b61405e0c98ea7091d40563038436a0271c9c3da501181461504121500fa00a1242806c6c70e49402e0d582a2a013158c2c25007891e401634e87b2a0071d3435750018ad209427ffc4e91f5d3ff607086b70b091b3e2ad86ce9ff73c6c3984ff98f5618727f0c61d1f7b1e9c3bf4fa39fee1acc0704f959dfe1c9434e848e9f271ccc36d4f8d80be02740714f7f80be027466c4f0783ca0284783848e808f011c02481d09efb1a4c36d4f79899a143274cce9903253dde0d9878e9edf037c2c186b78d6e1ed27b2c77f0de6090a7b0c01700dd3d6e2658fe09e8b0c1c1fa4f41818a038277ec65f089a123277cc7af0b05369e38c878891eb186c263861c8f2f0b9c3cb48eb85ce3ef2378c1ff0de11f9e23a8f448fcb0b6c7b747e38402))) (q (q (ReplayFast.packedGroup 6 0x335439887a50e6a1b0426587df0c2211fc629847d08de302c0c186848fbf3354240847f18a6166c088813f08fa16a42e98b6708323c6219accd509961d6c39587570b320f0407f8c0a86630a643ef4111866a0cc4656811119020d4c6298c0b005603f489582f4a0f701347b84805833e11b2088c111039606f44024f59863632fa1becf590e610cd61be8be719a2120423f833519720f247d68c0b002603dc2588cd506f63ca464084cb13a53f6623e847f06fe41ec235846d190218440c184cb0b5e3f64342433586fa2f9c6688335198e0dfc5eb4335866232b419a841d1e320df45f38cd1066232b423f837b06362cb41a88c80a2c70ddc235437d99a245b41be8cc69e3311f423f8b710c8e194c65f85eb07f62dd21beccd522c6302c0138f19197245bc35e87311e9632041be8bd6a2df03fc013847d08fe044c0c1862908dd3c66240847f0792004c07b8f19022e320435e87311e95458e1988cad0222072c0de835522c545b666a8c0b18a61dc47c48c808fa308f43e8516b89720f3a198c48108fe0cc465c848322d60d3400d83c8a25744ac39a516b866232e425c8fac866311fc241833117ce45a61b58f4ca2c311f423f899916ee11045be43318662302a3d0c7a10e661f128a9c47f090641ae047852f06990cc61988cd1076b0da4878433186620ed43f78c8099370db449847ef86ca24c21dac02701fe0b848b087c48663063c663818308fa11fc236818f06ce331a191c61108dd0bee00b80b2822345a465f82fb195a04441898c9a85f7454c1b3906a82230cd40888cb9064632048b58be722a60d3c83582fb06ee334217dc07700520b8426485130eb61cac3998f2b225a0cf417d83b50fde1b6a191d15306e241aa088c11122d62f9a088c47f1f5a12e424184810792006c1a68cad05be12dc00c8f711936302c66a8c53040203dc23e906b06621844237818322d232fc8a9834f004e01dc08886bb0d7a1a0c398803f1e960c8c5dd516ba2a60de4835516987f245aa198c33122a741ac23e847f08da0ae4235493188fe120c1a38345002212bc7944469a2be0d4c6564331a0d624bc2348c0b069e0cc4668843b08fa120c1b3837906e232b45f38c810a26009c03b84c90eb624a4455891d0e6a1cbc3568f67224e151447a856322a5031e06380c90d050cc623f848322d243c4656916d1262248c198891aa2db18a4835516b866a191c23e8653197e17ac49683fb125145a61bb906aa2cf0d7c3ad51659fb216ba835ccc720d6249e23e847f124e24a422088aaa0d7331c23f82b9124e11f4494843f125d0ea6065906a86470c8c6404335839612040de892507520cd48b1cc81100b0c7c18d8164875311fc2408b6708fa2da43278647037a0714663843d22ca11045959163131e06841bd862a866b0cd465683670902457c5954335887611fc2408b6708fa2da42418b4b100a0cc419a8b2b07522dac2b1837706f233445f387c500521cd4356915b22a719a405381db22b2123a1d4c5770902120c5a5847f16ce0cc4595843b08fa2da41d4837706f221f46688be70052454c04e8f95131e0acc5825165890211fc21f8b66a2c712045b751619f16044a202c4050ed61cb28afc47f09063d348788be706c233428aec66b0ac6078c80ed01d05a5456e3348ff722b340142c2501da03a1c8a845c7350d46422c87d4bcf81e601ba5e3cbe7178e2f3c1118ba317df00bc7e24bc7a2b2456c262875b0e5a3c545e38bcf0bb62fba845c72d1e2a1cd4351872b1e4e1374899803f09fe422c031515b80562f0a8acc34f21e245645eb8be2a1e311fc241852306892f5e23e847f0c5211aa5e3c4c50902120c8788bd701a23c2c5e3515986a20d7c5ed461f8cbe187a233c67308ce07b28abc06d04dd45564cc8f31887e26423dec4cb0f6e1ef438087331e620bca8a9c51322a3132488c459d8b3a17f4139514f8cea17ca7bac0fd0b36045c7ba8272a29b41f427f514b898a22362ef821f0a012226444888ca29301141065147800e0c128a2cc1f077915662928558a2871494158823aa28314942aa513f8a460d2289ec91108022cba89dc5a90a7a13f289cc5d909f944de297834aa26b04fc20c512d80ee144c896513389ba00fc181513189be4282897c4dd0a0144b61ad833aa2571b0408b5129803602d2838c1d920e141be07880b68f0f064c8378786a24f0d4c289854aa24b199c1695123884a0d1a020c1fd00f2010400651218d321cd288fc6830d7544760a389d2a237005c05a51198eb63da42a451178bb616b23e8c5150fa1445626a8688a227137427f4c3381720bca133cc3304cd444609f89d2a21f1cfc36d510d8446009439a872d0d463c5403282911f3d442e1488297145930ce16482cb18660b2416582132213003c102421b846e086c11a51078e121ae2882c1230bc61f1c0a95103850e2b22880c7a50b5943fe1118fa6a1fb10941e350fb807e0192859c03f028e0192831c075015130ce2568214966f145436e491398662cdc859891298670f4459d83fb07fe2452618d0630e151c16261870498470efc60fcf1b0e7922261ff840111112236446881f07fa2252343c7390d0d204e409828b10291c162cd8704843712d400b821a9837053c0324c1987163ce25f8c4dd05fd2b6603e851d06792a3624984708e0b17642d646c786c2) (ReplayFast.packedGroup 6 0x194c14182188ec7120424187628077019c03281d7007600e478c83e08f1b00ac179872b0e0203f413890bf13a51dce2408483172e03445ca47678e5e3d9c2a2431989e60c640554763989a034460e4319839606f418c816109ba137c616863f0296194c27986470be6177c49647198902120c61580d1191d0c6626f84dd0c7e32e418c8c270396194c14184d71f5e137c26e863f19721b5c0a382230e32231218cc4df0936120424180d1063230745d4831101fa051c4e98c6e8e33072c329828309ba137c26b890b06323ebc61346d78902120c5d780d117511a562f684188c7f12042418c5d01a230822ffcf0d0d35175e04182388a2f129c28b45359e4e451a28dc0eb00dd145e5e38bd2894f0dec23e84830b1e121e07883b08157121c055837908fa11fc402448780862f0a1eec1ff09822cda055cc090156303c60b86170c9e191c31581110ca62fec2f685db170502ae0218ff51785010e02183b50086044460783dd22a62fd42608c9b17fa00a41b080aa87bb010c8a98bf5181e302460b83dd0fde2ff2229c53509f902ae3ad8515047a01d41b0802901550f7e83e8f9e87bb0b6c3d087d08777111c1b8c44d16e102ae23e847f0e6a1cbc3568f670156152c191c18306450bf626f803d044208320c8c4d50e3106364cb809d110903260f3866d05a61b847ea404380863004064818d17fa00a408884c506aa1d6c3958f2b05fa0ddc607912d070a01dc289833d0e5e3d9c39a86a31e4e32e45c9843b08fa11cc23f83bb030605ac2378611224e151404e857706e203cc5d2803f00c20c140ea81230dae06421ddcbfd00520444262875b0e6a1ab405380d507420dc623e847f067609bc15a846e86770acc13742fd831a2ff40148111098a0d543ad872f1ece1cd4356807708fa11fc241846d08d62f5c0c18611181e029c2898c0b0a8906361b8818d06b62f5c607418d839606f418f831b02be3014088864708fa12043298c170bd6176459d40c997fe03241878bfc82031a0c1dd86dc8193010c6008101181e144c064410188fa11fc31491628193010c6008101090612045ff80d117e607f40888cb906aa00a4262875b0e660b7c36d85ff090612045ff80d117e607f465c8355005213143ad873305be1b6c3958f2b00ee0cec3978f670e5a3c54064854509fa169460b40c9890612045ff80d117e632e45c984730af215ec0648221031903263968f150e563c3428085b50f1e1d4c1c480c901960832080cbff05fa2ff40808c1685fb120c24080d117e607f403b82df022232e400c837118062f5c6078c170982144c1ad85990d2904061aa8111090612045ff80d117e632e45c984730202063618b8ba48203130c01e8221004201dc3ad872b0e5a3c347958f15041e083419e83390a0213fc2dc80cb0aca146c2eb90590711010e0498111090206f40e28473090630246008b930342305c16f807706b2130c6568bfd0052459c39587350e5a3c3479586a30d5a3c5462983f91972010c19e84a70a2e146c0808bff01a20c645f98ba5007a036411086831f3e019410781250baa176c2eb863f02a5040660b8c0917fa130c01491670e563cac1ac8077012606f40e281a107f2010c19e851b0a2e129c252833919723c9c16f8385031a0404182803f06522e92080c4c30052459c39582fd02021a0a0c6cc0906b2024c0de81c5034211fc59689910ee60e8c04e887e8203049c261802922ce1cc43bc87a5172611cc5fb8101031a16dc2d6418d87be1d9c3b186d50f1a06342438452808732e4261802922ce1cc43d2872b1e4e0b7c5c98473083a107c5fb82010b3643bc2ea85d70dba145c199878f0eca260c1ee83df00860c0a4c1c47d0902120c5ab8441130532e6240848309be13745f980d117fd314e60b8c090222191c23e865318a532b660b81110c8e11f4329831b18a730142f585d918a62dec220899699431b0c0aa4c93a10a0e1a06cc35f0052063406c80a68c7f1b2431f4c81818a079482980e098df120424184df09ba309661280d118dd314e23f8b74985b12042418c2d01a2324a61ac481090630d40688ca0981703542bb83b097cf3cac395875a977700a405586ad0e6a1d6a5cfc5250aa529a68028582938f036436a47df874621fa3b9c41d08fe29a23b7c47f090645a22cec76f08fa12042ce8b6c8edf11f4240833488d327a414489cc830f01142708302822311f423f8cd5030e0d3c0888c8122be132c2348cad19a20d441aa8cc717ce11b423581830c22302c015876f19723eb462985951fb11dbe2cc91651e9104460888c0b063e2eec0a48f588b3b0ff45bd4187830e320418f859c8e330dc4794459d9776061c640831b022232fc0a48c0a8033120423f83c91f5a006425b8f70830f061c0158c0a88430784332848d138e17920c3c111027e11f424081870ba63ec465f8335880242da0c3ccd5030e16642658fe30eb5061e0c38cd509961d6c39887a50e561c0439a8111173e11cc6298c0b0083166c36084cb05b61a1407e85af0b5a07540b5859d04e609c4223842102421dbc3b987090e321b5485f804120b5061e66a84cb0eb61cc43d287350d821cac38082db02222e7c19a8c530402166c3ef8cc718161a1407e85ad03aa061c138916d089a16ba8b6c47d090211cc23f8483170a2d6409490d1018e3c663b186b88fbf)) (q (ReplayFast.packedGroup 6 0xa5c8c64499893225b28d2c10b0791228e14b88a2a0af150482b4d8f84520ea236bc6d71b1e0a5c47951a38cd6160a8d0d0bf233f40142c0424d845209328bfc66920ad405e586917f12091b860f3866d09221b848134ec38c8a19442f64b6d96da0ff449649258cd615fc809902c866b0cd4492892885c70b94171832c9d7f12640ef81d9115d258e4b182891165369e84e8da720b5363e36b8ace812306fc0e380911e090e36293838d06891f1e0f287c68f97363c75f87cb06c60d7c76147c7813e112c80b45e382461f1c2f14f019e02416a8c8c66723212c0e0628b02a33b10240b0519b86f220128ccc1e70921465e0ce81faa32b11743154813a32a204c14b829110bd4656435881f0512218a8c9c65d2131222609f88889147229414588a2a323196c58c4fbd889a3ef2364c6c90f69463e75b8d8906c23a4a8c6c66b05a5462e1aa8deaa2e319943338b148933079c0ed81e1114907de0fb849885d30ba48b8496d920e07544b651898a4e0d228c3c08100fe0742294c5290471461622589f48117022c0e85183881a423a492c3fb124946060088238a2ff10045844f019e0218728bec16b036545ee220816b0fcd45e62948236a2ef00c479e4f5d9eba4342859c283050204dc10b46b9a1661ae2876d0ed14d545d628f855289c7138c286509ba1ae05a484d4fcf8e4a1b447e751738a3e1552885cead1d1e0d846c242e985d20b941f750f9a21643e2876d0ed11b145c609c83f4a1c737dc8718d52a2df0aac4d451678cbe459a8b6c175034145a62308436a2cf1124244514787ea451c1f743f7837e0fda7decfbd0c3932fe14b8cbe88c7118c81251658cca124230fcfbd0c3d458e1cf8556a2bf017c7714fcb9f96123a8aac1e103ba210a7acc665143929ce7ac8a72a29b3d740aa514b889a0322626c1e11899452609082910f8e323a2bec6630af9451e09a83cca263048482a4279824209e2893c1db2035448621b843102f20f2a618c6651861447e2db83e098630784618511d8cd2124285fc669091130c685f84011861445e1fe8b6aa22316e414885e4989b19a46268490a20b29c42248a4ea1db10045375081a102054a3e3c7c702a93bd677a8d8b1afa0d4c6c050e78c261e2a69dcd491a760d6c67550c386a60bd285bc13b050929ce27091488fa729cc53a46d39dca36e41aa8ed28bf71a743a98489092210ec0d287d2832f05ac36985fa832b06540d18196a1671c2413c5091855608ea7cfcf9f20fa0bb2842c9ed0516274283dc2991211419602882189f1b02047c65059966214fc59a4afd8a7e2bf281ac4610c553f667ec8b7e82ff05fc15440b980aa085a033c0b900cd40ce29f854113fd07b665c81ed016d3fae01e8c6e9fcb137c17e8f2109fd3f8e5858cad16f13f66495840116f13f5627f8f21041d3ed62008a789f6316e40908f769f5b19940f0840109210bee00782fa91b723741fd88da94e710041ff8a7294eb238453d83fd14e93e360cc80b29ee30d4c3bd4f598dc61cfc22b4f1986b60e1a773c3ff206932b60f38cac99ab1c248694cd18516233a65fc1df197d331e1488299134d32fe2008cac9973067c05b4cad8cda41947794c9b8bb63bb264bc01b0165323e2dc85e498df00940318c5381721dea2bec57d0bca1f0c3d64c4d8f0630d63d7857c985f1ccc5cb4c2d810602d2615d11f023130a676b8ee706aa36f22ffc025007a0bf42ff806293f726d44fd8543143d309e015859b1eb509ce2cd80fd04e530968a6875a98432e5c60ed12105f9305e07e8694981f131488e4c0b87fe44120abc1e102ad300e0eb8f8c8de308f437847e589921f92185c5c706153006261911697ff13547f54bfda1da3ed23f0c2cb0fc1047e1fd811e97ef13147f44bf589be452a5f9c02922cd2f5e2649126978f1104861479f85861e7a5cac23d17292f0e1109130975f171c8734ba983b240ca3e2c2db0f891efe16d87be974b00bc7894b97898a1dea5cac0750a2a08b25c9c4cb05e512ee212834a861712ec09c801d06160fd259dc5cf21212cde27184e50cb109e62dc82788713123c3a88388886b05d421a4983837e06dc0d047438cda1d0a493c53f0cba160a405c0c50ac60e22402c1f90cfe12623f7c3670f830234215834a8f43020c11d47738c8a193431547638cde17aa3b0c9b100be214a38cc56322b51b5e145828912690bde26a82f68d2b166c138411f8cca078408f90d08c7f03dc1e745d5a2aa264a28dcf8b02310dd63b087c0862300b4188433381fe274a188c04b0a35064607e859b1fca1c1201dc023216500d601a8190803300642618c348033006427987a100760c6c26a80351e5202ac36b81cb037a0714616815f029206441ba81a1124e325a01dc01909e61e84402832d09e6191c23e84810ca61a5427980ab0ec6444200ccc3500321c643d086d70076088c31f403b8fde13cc05587630f421b5c011877308e60b8419985d30bb217546168fb1027e0c4440287bf0e561cd43ab86c10d460efc1e0811302d600ea199c7ef0906120406886470ca613cc19983130bd50cce18c850109062d4c23e8b7b08fe2dd440587a10dae0c643ca879b0f321b7439987a506661efc2d48c29100a10fc64d8c2e900b12042418c248ec703f43b147ef8b361d8a3d0c7a1095a1f4601782048f4341ec613804b0396) (ReplayFast.packedGroup 6 0x8f4723408b8b1e155a043c235010e022a8f6c5c50be545662b2866922b243527c0c6691f02435287cc5db1b3d258e4b190f8a0f7132426284cb1de12c6e14a907a927324e41498b1aa3d715042a18b80a16342c453f85431721454e4888b2b07fe2cca666c4b5095e1432664cf471e0532a659d80b9175d31f62e2828298cb124c3e542cb85960b147f64c5189be13fa4b1c2cd12c530fe0ef81e310392f8e28a854a8edf25d459a844d165d083e26f8277043e14043ca8f0d0e02083c0038270876b3e2463e876f015600ac0888319098a0b6c1798be30e5633348f58c511952454c1da8c3f07ba3322628c35506a647ba5f1cf8918fa1dbc08884c5015600ac3ad87310f4a2f8c0884c0983fe01d43414be3999a31948f58c008edf3e2463e91f118a232a43b78be3076a33241b08c0898a33e2463e91f10d1a2f8c1aa8c09981247b466684cb23d63d2c39587350e621c0436087a5022e16b46288c6505221a528f8c4cf1f1231f4014868917c547be5f184a7199147b607e8c50a3d7166c628461f8cbe187a860d0c10c3147a62e183ee82f305f40bc51e78b86102c7a2417982f200728f2c66f0bdd478e304860b09793fee2658ffaa3c300c40594be780522f9c19c51df88f611dc03e851d067d477625a8554a3a70cdc8e98450a3b7091413551d9884a006c1e6433988f611dc19c445188ee11d42284ffb85e63fec8ebc47708f20ef62cc83bc88a3185c22851d58eda1cf219bc47b08ee144c19b4bf188f611e45f8433980ee0ce28e9cf2b0ee905b601f830080f73c7c03d822f02da1a0a886c5130679428601080628d73137c01e872b221a3c34850440f881e46aa08dc0cb023503e607d80f901fa1ae28e8c2c90b8a1962198c1dd00be0cc289bc08f226d44a62e185eca1cb004c89445cb8b960fd284fc2a7213d420e0b4905b210643922d1c5a30b4219628e7c35f172d40060eb809d0325318e065900098c3318c63081d08b8317042df84bca01b0a4c80650b583c642d28e5c1e3018a19ac2b18ffca38b16dc1ff85e4a387142c8a750d983c6017c85ad0d901c1403602f90b5201a3bca88fc12307fe447a05dc507017546e6325840b0ec5435633490d48177142405d51b18cde18aa8d5c5c307e946467c881a084a3078c77f411b8ad241b408d8250a2e7436406f503783c640dc06d505d8ac6404a08ac5630229410625684b50aa5065e0eb809d032d40b62958344849f14842a941a3845219ac2b281a3049e06940d5905c83471bec7a187130e3a0a8c0d1902c82371d4c37f41158cd6410416840038236000c08a517181fe03f4735511785260a1c4794b1d8cd2197c58e50b78cca4642826c66322e109e614882789f3b15a48264c93804a2e4a231c60708c52ebe2e790b6817313c405c4afb826a2eba080c2e102012ac623d8c9282e70b0c0b9411d82420472171c2e31f3927f64fe911715622bea88bc287052a2afa558c28f156129d68d5911c91b70a4c14a892c8fa729d43e988da923346e488b891915f5445e14a829912013b6e332848c9d8f15146d5cf6905d92db67638dab06aa3b6a1f4c3e9079d24661498918866b0cd45b68b7a8fcf0afc3f34e1f91b229ac1fe8a66960f387c5bc496b961225ac2208b06a10b11443bbc7770e5d1116222844b16e11aae07986aa9fbf132c0158fdf0b611aae2c486aaa00f0a5449a49cd85162732716c5b909f615f2534c66914d242fa588c3fd16212bde48083fd15ed387e88b892a9a6b2adc14689069a2319a480385828fcf05a406587e69a072314507840114151f9628985151c791aae07886110ca20ad47168f892362471414086ab0746471c8e490850fca336c67f823d1a220d8469a821f1a05344651f8287145d33fe688821f19fd336e675821f19b51f96111821d1c0e359c70f8515004208f43f249c99182279414489c88d570ad41348245238a46c48b9877308763e2471680f10c2203541d183ad238e470c8e486ab19c2342c6908515047a00a43f246aba39600848e78b95047a1bbc355906306c2463c1108e10a39f380c1108e42a39735741108d88a10b42148e5903f13fa15048e6c9ab136e0a2c4d349fd93fa279414589c8a39746ec2a091b8a37726ac45b8297136d38b68b982b504d20ae4122865123620a047c480d5075a471c8e491cb0f62058c1fc91bb1a1338b46a4821f1a1138b6111821d1c59472e6958e171d2a17fc75b51c9899e138a8e3cec3064e46b28e2c25704d1470e8e291c30a8227b43a18a168fcb0d843f251c593561d0c4d951c393ca1d0c4fc5013a02640b28e0d013059d46ee2ae8651210a46ec24c903f237a46fe4f589cf051628628dec1e72379421650e89ed210a0a5c81f88c8a37b076c4a151a3935632b44d940c9948603245355013a026468a8b9c3a309a645ca8ddd1bb22fe252a8ddd17f208627aa45dc14704ee22ea8dcc8c113fa0a5c4f24f53852a0a3c51644eb89d63d4a8dbc0251eb517fe11085fea36b16642d75085a10a28728d9ce151d56088469251b184b60ad413448ef851623ba8d7c4c109923b228d6c6450ca217ba033c77b004a019a75fc02b1eb5126675f8498a1f343e446951ab8cd245623a8c75120d946a62208b2c99a305a48384ab385222aca4b1d0f919a22382451c8a312c5415e3349056a34f15048d1496d83be)))) (q (q (ReplayFast.packedGroup 6 0x395c26b869b1e4e1b7422b85950f6d025e32a8361062a399c71980571c1613841958d17007e00841938e6d1cd60f4c18287410d46168202bc3610caa01d40ff83151cce0b741958d17007e00841938e6d008a0d8c737835b1cd20d3c02b86ef0e7e1d7434980f7012e106c2128e6b1cea0f4c1de409789d2164418a8e670656345c01f83271cda025c7f79065002e0d1c1a583830972333418091ab07a60f3c735409798960b2c2c880a504b60964274809704fa133c286879701ea004478940f5868e0e6423540a589d23cb410b8051009e025e0e887ef18fa333202bc05701aa164434a826a80af145403a823d03fe19541b083151cce0b741958d17007e00841938e6d188e0d8c737835b1cd2025c34d869f1e3e3c9c03d86830d4e2e5407b80a5048a03d4705864909d23cb41808b3b21660f4c2e480571cd503d60c38457048e092483683d707a62ac43a7818b020d025e1b08655062a399c1958d17007e00841938e6d1e1e018202bc425079d011602b865506c2011470580551cce012c68b812701ea0b5c137405786c2195407a83631cde12541ad8e69069e015c733831706260c541c58d171cda39c41d88021098215dc3504057840e011400b83610caa0d8c73781b9036e0d6c734834f05f2138402b8329065639b473884c104f2115c0c383d30706448c73540458caa0d8404b8d17062e399c07c8e0b008a0cac73884dd09820ca473681d307060c0c13ccf270f2a223472b41d38caa0d8404b8d17065639c418b8e67065239b407a83631cde12541658c4b06b639a41a783b10b12164c0e98e6b084a168c8ec834683a71304005c00b1ce903e607c865506c2025c68b83171cce0cac73884dd09820b741948e6d01ea0d8c737849506b639a41a7824504a61a5471986ef0dd63c7c11e85150de21cfc78a879d0b2a074c1c183b10aee151c27e85a51ce9074e26e82ff07a20f4c87e8e6a812f0d8432a80f506c639bc24a835b1cd20d3c79783b107060e2c733803f04f2004400980971c1603e434a86ef0e7e0ee41808e7107a20c9c73683d31cd610948b584ba81f30d0c10940978caa0d841ad8e6901ea0d3c1b18e6f092a0ec41c58e67007e0e0c01081d3188e31240c387411e4e1a8c3ca8dd1012e306c73840978d461a6427081fd007e0b7401084c104422f0c85085010076025c06b80f9001909e632a836106b639a407a834f06c639bc24a8f2f07620e2c733803f05ba0e0c010805903a6311c62482e703fa13840c387411e4e1a643518795183639c419684c104422f0c1fc806521421404090809701ae0a4413c81c9001a1c2c07d86be98370c9c73685a19cae135e10e8c1a85cf19541b0835b1cd203d41a783631cde125479783b10716399c01f83831c160b9c10982190d2a135c377873f06050b9e32a836101ea0d3c1b18e6f092a3cbc1d88e0b036e3d541738343836e085c277828285cf19541b0835b1cd20e2c733803f05ba0e0c01082e704a61a5471986ef03fe01d439f869322660c0407b8e71003a0c9c1a18e6d07a639ac1e785a105053cbe010805906c219541658c4b06c639bc1ad8e69069e15dc2c885890736164c73884c1024e399c1898e6d0d42382c0688fef0b9e3d1c32c842520591a8626f803d044213fc3cd86a100ca3c3e0a78e56824f19541b0835b1cd20d3c1cd8f391c66145403a823d03fe164473884c10aee00840e98c4705ba137401f8f0f04423f9427f824704921e54793868300f643d4899812715613c3e1b086550b2239c426084dd0aee3c3c3ca84ff0446395a787cf1f1e4e192489947b787a20f3a3afd1331e5e0bf23acc7ef03a10ee639f84dd05ba13041b183610caa39bc1ad8e69069e008401f913321ea0e0c08d8f39068e38cc21281ff00ea1bc473583b90d2519261ad83610caa39a41a7838302363ce432446958caa0d8412282530c932e5471944a98a5610a41a54239811e14bc11c438f8b460f32044c089071e0d1a229c4292059002e1e984dd05ba17642cc84a90016001c182873d1e4e1ce43d287950dbe114c2d444a98b32137426383d30bb20efc3ac87571e2a1edc89d4113829203fc1708027007e0f4c32484a909460c143a086c10d460034089809500c119260a480ff004e00fc1e983bf0c921d7a32ac34f05ed192636086a30226027c0304387884a0f3215ec0c503b20af423d918d22ba1c948be83868a97171481f43878e461ebc39287530d6a19ac0f190c50ac60314260838701be144c04e80950a963c3c88641cda05203720e4c121220e09e20ddc1c9039a19240dd81c3059219541628c6102c217bc3d8420b8e0207f42cd80fd0dba1a0c1058694a3eb12e41e643ed84b2085a071c3ed0619037606e81a501c547c616081210da941160629044a0070314801880aa14f40c40b490a684cb0ad4132881911b20acc455809d23ea24a48f8892b125e429448e826311ce030c8518397122147de1d080b68df71bcc37d51f5a3e20eac49551f191b2099440c82b31156027415a892f0cba14fc824892923e23a641cc87b3218a2472301c0c50c0547ce10e82210bc947c615988ab089e47be1cf891091fb41047bc4265856a24bc8f7826111ce2364132892b0cba159429f81af11f947be15991ef115523f615588fca3df113c2268911074e24a2386c70d0f69467e8cf8ff69c8f) (q (ReplayFast.packedGroup 6 0x2f6c021818f0292057c0d088af087a22b2019c03308fa120c2438bea806711fc2418033068a3e8c2c78beb195e44547a64fa38b1e0d5c1a882f7190900ce2c780329897003c88d45318b36312a019c6570c9e24c42988beb00663d34657835119093d361ae835718e500ce01983af18592fae7a68beb06b232ba7a6c36306ae2f6a498c47f09063d344988fa3190a0d8c5e94fa386ba0d7c5f54f9388fa264c23e847f088a2cba2a8c54d0aa217027c0c02d20f13dce22487428ebb43d4111875c9ee3132c1ae861706fa0bd237cc09d0df13dae2248f949e9f181c81a4f478cd2161279fc6cd20013cd676f815e9e6713342a944478a12141c25e4197888e065a74cc09f1d313cbe2248f7a9e5b05c40d04f238ac61504809450583ca3e8a08bc001000e045a281d10f0605044e0ed811287d711241f5449b8a0a126c2814015802a478a0bcc01502f105c600a81708177005405d45c1802a1702048c01501213c3e00a90c69e0b00547b94133802a04ca76fc0151e0904e600a8138803b005400e44bd802a12f2762c45f10090b467e782d09d7b0e6c1a442ef80520bba378c50b0b86102c8a741c383861bc2734c1db1cd10fce33c83f297cf0d545f346b9843a1ae2276c66d2331038e27680e29ce3181c8b44bf389962fca61fc1e7187d2c763368b1c8107020c84f40cf802a033a020c477008139be1608fb09cd7076c7e54e698cbe3ef208ec2010239228e16688a2989b158c6264e6789921512723ce73001635c2719c0a10a823dba705c02921ed37461228f6a9b5313ec2c2440f8262103a128c66104a115762ae8b6c9b43031485a4d3983c6463268bc41121b533260e3825e99370a4c86c4c8f8ac631f60f3901298a7164428645738ae6097a318c2290aca18c42bf4c498cca323a3dec59b0f7a16b2623c02b09963e3a614c1e70ac62db23b3d1c506ea447a134c25304d112862508766887310e4219860708e1306e505894913d2452c5084b6d8cd64072167c55b0e460b3a58ac6750bd92c462e291c28def1bdc3c449c78142037a482c66f0bd9123632f848c8d33009434c47658eca434245acef71b0d223615984708fdf30a46d48ec506b636623dbc1df23191e760f281030142417a3cbc72704a11d76791912e8eb313145fb84dd1f251d3e0f28f808e830a548a5473f837e0582093c6690ac61e3c34e81268e17027483846f1838a1962377c58f04dd1bae2e282808dbf3d3c89646db89ae435234fcedf0d3e3af41ad8d908d4b2db43528ebd06b2364235fc65f22f51a7e1a9869e8d4f0d546d646a586a20d7c6d046a19a720d54673469f86c2368234dc4c91ee11526264823d0a923da43bd469998a6019234ac64b0c8217ba349c4710f9517d609785f4883b107456c464981420372322c1e501bd168633180c50ac613ec7fe454782460ff482a45218822201228fc09d2149146e33184fb066114062b1917e89d704c41f844e183ca122c26bc7830ab641a224ec7b30d6a037224ac22908d741a482883a8885b034c79a43f38b8a0b241418281039604dc275865887d714f468843e983d245b21efc9a3053222d21edc659085a0e3a1e4c43d089626421e2c44d03b640e21e0c44914210ef628f85210cb10e26065856907110ee64848b1116290ede2308f3e871b194432285f28687326c77543099f6a237a173c02b0eb50b961728309026a0b9a17fc4cb098a3ae2173c3f3078a12f213cc0290493131426f8c24848f20e41458834841f099448240a9805201d405486a50d5a3c7c39a822d093a1d6a0e9c51b0eb506de1ff8123229a447a0c3c3fd0921049e0ed8441091d044e2a0844b1a21041e01b850d1d55040e0f2916481f304bc83240f58b36083a04bcfe7000501be1ef8b9680af07c437240479d76391c6c6404589be2232005c3610caa025c68b83291cda015c73884c1062e399c022800b1cd501161b08655008a0b2c62583631cde0d6c734834f084a0224085804723ea1fba023c65506c20d6c73483631cde312c1658045069e1094044810b012e345c0e8804701ea0d2c1a28011073a01bc09883c881eb0d8432a82cb008a025c68b8c4b069e0d6c73483631cde109404481d102160e3489b8317065212d425c852b079e2cec1f58faf0cb2097c079859305b209b204bc057008a0d8432a82cb18960d8c737835b1cd20d3c02c80971cd61094044810b01ea0cb41c58347068a023425c83e903a103d60858425234a0e1c1f284b90eb1025e1b086551cea0b841d983610caa015c73884c106b639a41a78599012e399c1898c19071639b471985d9014a382c26f822107ba3cca052ccc901a1025e2cc83610caa015c7388097007e1374170802109820d6c1b086551cd20d3c20d91371c6607fc03a85150dbe1b6c39c8693076e43d204bc65506c2015c738803f09ba166417080210982311c624835b1cd20d3c04b83db014a44cc1c18f391c6607fc03a851507ba1bc436d869b0236091c836869304421d5408189c700c502962cc83b30e7a3c6c1e091711ba1025e8a290f480af19541b0832b1a2e0c9c73683151cce0d6c73483631cde015c297834f011e12ec73581131ba1015e32a8361062a399c16e832b1a2e00fc01083271cda01141658c4b06c639bc1ad8e69069e38cc0ff851500ae382c2708097084a02240858e75098e) (ReplayFast.packedGroup 6 0x20521bfc37f08e11d762ed875c8ba308ec25a85d096030c8c67d814b1a810d0e85c834295cb364c66c814b19cd2b0e6cc85db1b29281e18c810b07952646313811092d7364c670493b9b0a17646c44925a31637c2485cd4f1ab20d4c6a848898a8624ea2e4cb7b170611344cb44bd8b9a172425e462b911218aa21bc179086d14ae29581108ba312e42e847a1895e1e8243fc01b02790a9615280aa9037188431281108baf175c25786888fc70a4448340f58bb6130c07a47df89a62e7a3d4c09d12d1049e09385528647053c0a38df682e3173c09d83231e1d04ce10c8171026602aa320c64b0c8217b23c5c1e91e39049e2e081268ea31314612415b82b2056c055471b864602d2077c1710155039607780e501551c1676f80e88ad315a484a4685909a212c1458858858f0b1c15882a70d02073a32cc621039d0fc65808289158504e609c83f08caf4754201442f8eda100a0e1c42f0385194e01382770fc5191e00a843687b30f4c07f859918460f622f5c6790bdd16b61a0843282f7397c07e8dde82ef05ec0bb801c8b471d4484e459d8372413a29ac2c9025e02aa126c565049914c60f981312339145e067825e8a0b094c11c405187160342027c051009e02aa241c4c305e5120626a8f1080cb00fc111806488ff130c7854065828e008c032447d89963fa2239c6851f162e4a20ec3510839108e2e285ec8033006483c43db80323e021dec01907790f5600c83da871f00641c743b580323cea043c019010d0e1600c91a4864700648c343198032168a0e8c01923a1073e00c8b3682170064085416580323eaa0aac01917f9049e00c8f048223006432c40ab8032074204bc8c514160ff450340338c520ddc2ab4019803205940e7832b0222025c65a8c05198614142628bf70e6a1cc436087a50065025e0b28019039e0cac0888b9d0a0a016423e848108fe0ecc6618c05189e00ac5fb80970b361cac39a87311d7e1c0436087a50bb6010460b86851dc604840ea8b851eba0552019c505005600cc1da847d08fe3d2419191b4812f141466181c5189d00661c2811100320c641ea83d30a0a02ac5fb87310e5a1e9478a85050156044426283f90c8e194c2f5809718ae03f428b8c6a812f141401584c508fa11cc23f84830bb23afc38284230b2e16542988b9b0b3a2d4c5bd8b75024e025a298c505090211fc1e780f70a2e311200cc505070a044426280190a6a02ac01585308a6b0c5c0b2453185e61cb478a8bf518b90c6623e84810a620cd41c2813f022202ac28284c506322fdc4e985350e5514c61fc81650c8e194c32b45058a0a0c7c0b245058e360fe4644853102ca0164019864708fa12043298483070a04442f584c30bb20cd42d68b7b16a61ee40368f151df6108c06285048e37073c63c4657865617ca1c2c32b02c9073e1948164839712c428641c589963f6a0dec59b04ee305c79b8c0082cb072c23e8481037a05940e2815d08320cd41c281cb0ca60a0c13287b0838b194c32385ed064e17ba0b2c64708fa1204329847f18d6059448584190ba617b41908c5b17f63afc2ca8599078e317a0b2c1cf0396191c23e8481037a071432985ef02ca0cd4630464f961a3e545bd462b903a206c1fd881e8c03163447e45bd9e961cac38080fd0b36305c2658f4b07761cc414891008a2f052c4e9410587a60f6460f8104870b073c0e581bd038a0e12220c2b704dd108e18c9138883f00ac04b43d987a6115a1ebc4c505cd0eee7a5802b22550e166308bb5028e30120ecc2952205068e4c9898f07f6265a057c6b9172d00ce323864f087602bc315803306d2068a057c0af077645820d1c533015e00cc23e847f09060eec8b0854f034607644c989811322265420f856318fa25ac1568967057e120c4c0856308fa264c3348481131e072c23986530f5216f4141896083b302bc1dd91610066153c299847d090211cc23f848303b211040ed8b67169a2dcc3348563202625ac1568ae5057e05a41ec838521261a740d983d709210f6623f8483169a0f643d9875310163e7443f826115390f6623f8483169a158c334858283b314cc05783bb22c211f4019854f16f2120c23e8b4f0ac60ad48218b08834702bc1dd91610066153c2998657039e11f4240847308fe120c5cc87df14d60ad41588993169e2dc45b48b7916122b9c0b58563206207643358601214e2494392871d0346089c38d878b153e108c1ec8516877702bc23e847f07763cc44c943bb88fa11fc1dd47df8066153c299847f09062e8c2208b4d16e62cb43ef4ba38066153c29980af090626544c08b2d074620a2596c5630cd23fc480f49f7818a158c29f8f6e815f00cc21d81c5037a068405782b312630e8413744a780d20072243c3fb170500ce01982b9090d10fe4ff843f13ed00ce019847d08fe129c59748ad9ebe2caa28bc25f040e0062253cb35087e2cb2243c03308fe3e4c0afd1a912e9010e25c84b10aa900ce02188ad0066121a021c35106ae0d640198c85094e2f4a019c31d115a010c1ac80330a2e00cc456804306b2057c18f84a71745057e01988ad00860d640af831b094e2f7a0afc0590396191c23e8481037a194c1fc85eb02be0cd2019c033115b43c449840438086121e7a68c73195e0d7c2538bda808700cc21d81cb08fa06f40e2847f063e0c6c5d88ca5094e))) (q (q (ReplayFast.packedGroup 6 0x231c50b89f922aa02842a085810f661ed435a872701be34e405e89eb07220acc3c280b71b15044e3db8841073a3ef446488c11186158c6148113117d3ef650681e113ea15042c087b30d3a3dec79789f1812e170c8f289f090832114407883b0a8207841fe858110821ecc2e1869d23ca3cbc42447b7918e285c42189f90a8216043da87270f6e27ac15982b51296155c07880a31b153ed627983a3072620fc7de8fb4917f22fc159889e9f7b283441f80970b8647945008a1122ba41244f482b312913ed61c984f3142e280c2b180c522ba27ac159894b210e3ece15a8a1a9f5f232c4638665075e203c0f283a1073612444608faf11853ec613180b8927724ec6c64faf8142135a654c261073a32a41864fab873a0c325fdcccd17f53e8e7cc823d21793e761d189fa9f27137c36e452984ae14a2066c0cd0ae53e2e2e18e1e8e1b0e8c2ab457f8aca08242bf870d04f53e0677987230f5e3d7a7b0c5c3012d3d7e29f85809ebb15948bf4f538cf23d4a4e8c9d10a7e27527a9c67504dd27ee81989fa9ea316442f84f4d875a0eac1374f49a31a0b4c8268b8a9e771d0c57b4a1f8972287a79bc87d10320ffc4424e738b861aac3378bf702211116222899282df2dcc0b78ae89c43102c8d5450794da296c5218c2914d5049e2668507024d379e4368abd13ea244457a8b2f115a04848064d4f96fa3d445b74ad58cd219745be492595ea2cbc62d86e086173334266830b0c4a154a0ccc19d033202aa485c28d15a919de33b91ec916b099454f83fd153514ae77b88b51c420d446c04527921624941ad83611bcd12ee25d84b9070d070e0e18d4e86970d2c293852a877b07445ba42c9859217141de4e219dee35f26f5c5c123c9269e14c828d1591233e46789a69b2f173481e4b1b9eaa106250ecc8505d124e649c88c9143a27b249ccb1b1271194e76b8d971bd63884739814b0ca5233e4678a2d051a234a4f3c5670919272e4d884fb14dd12de52b88d507fe29420e5c4b703950a2646189cb0512279a55ac9e9195a282a234c46911e22ad4146820e939313d44e44f319326263c1fe88aa943f12c42a949e1929a287c50b8e6913bd253e4a78a191442369c4f04a1d852e2872788cb3313ea13ec5984efd895a477276ec0131f650c261848a7e9d9329544d684fb14ad1a9e76e86a71d9115261b08548890700ac2414473805611ca5fbc0bb23711c1e22790828b5b198c5fb417d83b63bf2071c17d0b59014e02980e2840f10941b684af0696006c25883cc82cb081c0b240418e0e0102787c6632191152628a854883930b040e4407b83fe01ea785c66320113c160f491909cfb08847f24a3f94a632b451f4d3d9aa234f44c94971a15a25c42258449052625426fbc29910d532160088f60963f32148dd49019dda39f40e28df683b3076455a828f161923b648089f889eb13d44764b17a16e197c58f47e3962e1f8a763c6830e560bca750c4b5042f005c10b4c45941e27a414b88c4962f31141498299162d1f8e4f58a19052e231a36bc6d70fc5273650789cd13d127964fc8cad13c937c61a98ea0970b26ec4fc89ff13e6168c4a24901970a27fa234c469118923b6480828711d927c61e08b7c91e30a4c14388f093af34841b08d2a938b275c4e2828b13c124364f8890c9a7b113c5be48f9921a23e432f861c998711246614ce59a7a33941a98cec9a7b0d841aa8d3c9aa31214855876e9a9f042c1c749718892112c4b84cc38cbe3f848b34cb588922d52612c8dd14f60a5c5224215865e1f2a109c215184a084a657c08d068d254e8828a6a8e83295c5298a3f14b21d044a948cf85260a1c4674ca5995a2372644c8e30892235263eca6f18fa29aa51bcf5314920a1c51b4c85990a292414988e0990b0a5414c88d2934f26ac45b8289134d099e103821502cb099c0b24c7d87f6299a072c19901c931e670882211a41317e86589489577112462f487f90fe02aa4f8c9f1051a2aea4e7c8c713d60a244e74c7395ea1b8459743c9965e057e1e4815e98d746144a44c6193d628644ee894b0cce33425cec2bb173a0aa262fc44f1295306e59a8c1b15ea25d45998741165d250e4a789410516250a62ec4ad096a46041024c5ba27a2cca4ecc22913b11086200842098af132430b8ec6989f3a546be823d1c7531168038906810f08d443f8086984b12b48844ba780220d221a2c345174e0d1a611ce3f1d5a08f46c24c1f93f21b844f24c0593aa27c41458a2098032cbc3a18af495cb0774415496b95ca25aa57dc2a9057519665d281628617196447e42e586160b9457d4bfd899a18325fdc4cd0aa9196632c8f788bcb198c2f24bf78cca196c5c64beb810a0e425cfc525173e170431285ee97bf139c2e54bdb8292349a152c2a5010d18361de85528a5b14b45ed417f8c1a05fa1edc02d1f1a0f6a43fc01710fd2f6e153823697a70c641e54bb59b5a176c6d844238cf2108a5d8c04f042507ae0f581a08c47188c303902d0f9526463118990878f44841e34ba383721b925cec64b05052e6e35582ba915b22b459747a1a2ee1a2415787a0920b17144824b998cde074241ac835101d2e164a28da713b120d6144883496eb059410c4b1983b6075c4214b13963224341fe8b12960b083c58283fd16112d9e0188c2c8fc72adc3f18b16966f0e6c0684b2d83c2) (ReplayFast.packedGroup 6 0xcd41f783d5084e1f2c1c08c5a8437086c066816f0afe1ec211fc4bd0501086e0668197899e3f1a066c68d019a0e8c137871d0cf20ad42f785c3160e09946a7853f044904f67e885c517320a0c1f9849d037e2bea066c0bb0596033410d86eb044e3c4c00884cf02de065c09e823b1bd60aac1578b1d09ea126411f8971121a150c24786f7048104f605d82cb0e3a033410d86eb044e1a5478980130022003c7c4816f032e12e429782a9077219e415982b505560b5c2f78bc50b86095409e80ab08e244840c043b989ea08fc2a0852702962422154c71d019a089c0cb822504821bd43919027041d033615491ad1e26007c2678f890e3a05bc05d83b9019a17042f786790395033606686790bde170c4568541160d0ee62e982250ca60ee422385951eb638bc10e8d4a8773099406642a9a35a1a5438e84f3032e3f442e28b9905060fcc7aa81bf15f60aa44c1843b1f2a2bdc1dc8b130a823d7c11287ab11f1018601280608e3b13340b780bb05960c2c5cf8695235a0c743de81270e3a14b415a80cc8f7b0b2c18585d3029e052c1468cf719fa132c3de8cf28e4f13142648eb6854b00940158cf4819b3fb4066826e84672e6433c823282df05bc15280bb0be23e243738fd909f624b2373cde11d263ae40e28e6084d309a4078833a8a9b03c42cf42a582de15347c48f130d1a133c0088727054a3334163850c854b065c7c4816f0a9a1a3478987270022427c15284f30dcd1ede48b853f12351c9e62780470e4e07143dacde31b8a08f46a647279cc638c411e8d6e8a9b05bc165830b1f121a348d681270a9a14b618584cd173e1a548d6871d04ba0994296454d8a4618a42a6852b12211c767e88b9907e608ca373c92f041e3e0449545b39c86342c1108e02893f362467082211ab90b561bd906e84d312cc1968fef01e213c47aa82e3016d097615c82b30467408c2ab416f82de08cc11285f1032e100412e816f046617c47c482b5056209bc078822512d608f47cc8fa10dcd08ce0b78ff512d617c40cb84010466155c1d1888504de02741598996846705bc2f88fc50022003c2d9416f9e261a34267801104d205bc666849f0a1905be0cb8f890d1a3c4c134896b044a08f47cc8011213e0a940b7823b05560abc13783a308e235445ed8dde82df065c7c4868d1e2609a44b58225047a3e64008909f054a13cc1fe816f093a0e8c13786790bde170c43e809d1e6105be2978ef505aa3fb411982bb0b7e3bcc3a1871d0e4610ec38887af204a05bc7af8b348b7f2bf457c42a5856a0ac48d891e504de3e8421d85c31dea0e8c79d4269899e1a347c4819707fa0b2c1858b9f0d2a46b47cc812704d2155c24e82a51fa214b433c82ab0bde170c6a78b071e622b8c824822910fa098445a452d95f63fb40e0825e854b0fcc81142698a464794314854d0b8614ac456425d9fb214fc5c1421b84d2094c15582d905ae14b410d917904ba044413e82a485ab19e415585ef1f42170c77a8b390a7e2cf20e5c26f0b7e3fb20cbc929039608940cb82d5039608940cb8fd90a820ad413783a312491b9e77a83a318b50b4685c8d2b1d2a0b4475d42d585aa3f622e7c55720820b8a0e5c92903963e240cb80bb0b9e155c19a8fd9065a0c1c1d1888116f62d3c2d0c05f03ba16822e7cfc50022003c0cb85b3859616cc8a182b504de3fb435585bf81ce097a2d9c6250c422dd47aa83348b630cd419685ab9eaa3c0a217c7310bb210ba284cf571e06206c15a85cf04de0e7406841cb832e133c28684e51f8e02ec0e58509126a0a3c479857f975e0cd2284c299051a0a0456741cb832e133c2868f1300221a340e58ccd1252127e4b58225047a3e64163c23b05560b1a1bfc0f11971072e0cb81cb11fa2fec7bc84e509ce0da419a8fc1228e06fc7384197832e17c2112cb012179065e4948225017614240cb8293051a127c1bf85c30bde19e47aa8ab686ff0dfc580449f849e45d424f85c30bde19e4584449f960a19e40e88ac4832f08940cb90bd16fa14fc5bc449d8566408a1bfcb0705ab14fc5be42d1a36e166c7314225844a24a20cbc2251e66148c284855709e6065c1688b06832f155c0cb82d18b8617bc33c9022832f45d450f824f0aae02ec8118679056617bc0e885b30a662b546a78b691e622b14091857f153e0984440809d032e25ac5b8837f2241089605d91e50b8a08941468ac4844b47942e18b070c9613cc05d82d5236210ec15c82b1056a1264582866b231a1c8437382d102920892168cf3105a22b9a16ad1e50b8616fc28484470a9a148c4568f890d1200cc295414d8b62127c2d541139eda348205dcd030be2283405d8f6123c902ee27980bb0226053481985570b021ecc3da869d0e4e2c04466909d05aa22fa0a6c4f30176044c18a8393074620fc462814f012e2cec50881e520923d7c3d986b51e82251c1598288817717c42798113118e053c0a68a170f6e27e42a0849d0b021ed439389eb238e0ad405d884093d7285c4fc85411436155c32e8eff01e227ac67682b313e3028c4a5449d942e150442180a1093a1602420cb99139d1ede2798113118e053c0a68a1707260e8c501883f23961edc7d989ea8f6f285c5018f410d6e3d7a0cbc53f0cba065a089c5f109e60c547da811301aa0ec48d687b7141a27d42a0919f089227c23dbc0d509e6)) (q (ReplayFast.packedGroup 6 0xa6c05d81bb235a049c34a805309e609bc13582b30cf207447e88573056a034c0f581be85370a0c05d81bb061608da141c58d046d06fe46e88e3114211340df425d9a4a442c02f884e846f007c05d8f890d1a08dc1c988d912d6293c88590e31602051c1b08d30846f1a3400f84f301763e242c8823703d729b40f58a6a846f237446f88d70cd2158c2c287b30d3a17ec85f84ed19120ad4469423394a629347d690051e1507ae0f0911d0f061ebc7a3856314b5070e0e180aa817702ec00f84f3027a387c2e18315167617ac13788cf073a141a0dfc8dd11be235c38c8810827b007c87640bb803e142c8764053a35a04f200fcf89003e17c4029401f803e014c11b80bb03761a548d681bf024e3f4411982c8837f02ec11b8053003e1a340dd91ad0d2a13342798533173e09740e58679056a17bc0e88127143e155c2e18523074609ac12f80d3017a00cc296912112d606fc0f582c1051a04844a48a0b14221afc50441eb958a2b1c6268ac0837f3a3c7578ea91bba1dc472e413d8a4a049a00fc0530be2007c11a8053046e02ec068868d0afe3f442e2828306461a548d691e5037e04f41f98afb0b62059c13781eb08763eec2df8541121103463468c22803f014c2f880530ba608dc05d80d11e26007c37585b1084e0a6c6988cf91a8634641f785bc85370a6c70d8de9117639b214dc4c907de1dec39a870f05360b3413783a313910a6e14e829b028e370413b8dd2884f142410e8d3119f2350c2138d188a13386c6e08e271c1a109e2648f8e87df0d3c2a0835d13f6285c7dd82b513d90b1e0cf854c81a334947568e8f09921a34885877b0e621e9475790ef1cb9014e7c48053058e08dc05d81bb01a20fbc19683a30a12155a1f7c0d1046e09bc02982c7056a12cc7f78f550b9d034621380bb046e0b1c02980d107de17041d180330aae246435582b10d4a3e840e545c1884e08dc02985ab856a1c32213c0bb046e0b1c02980d107de09a4299826f056a0acc155855713c20d3c2d58393084e170404e9155129614044a345ab99ce36b46c880af1ac514be05180a11041109e422880f108620f48aa850087df09a46928eab1b0a3854747803d098a0a04122826b1fda035415a8c6f069e155a140c2fd0bfe1b8c0508c2e81a303c411b805304de433415b82d480a70b1c05d80d1084e014c11a857f18460c8c46583ef0685014e02980d501760b1c06884271f120a042978eeb1a823b2c6d78e250c561ae426285cd048a473c1a78fed1dd20ad4446452f81760b1c7c480d1084e014c06a828107df014c11b852f04c20fbc49c452f80a602ec16380d1084e08dc7f682b51f390a066928ead22163a3c70a803d235e31ba029c0bb058e0344213823704d609bc1228053046a15fc61182b3056a0c8c46488c7101e227c82488cc80a73e2411b80bb093218ac15a89fb069e014c113823d0afe16ac297405381763e2424c8237065a18ac15982b5055627ec4a783930b820a444e8828100a609fa315ceeb1a823b2c6d78e25098a173405085fe8b9b1ae43bd45c19196231c407889f1186040c04e84d689333494755910b1d1e308470a442784d208d42bf8c2304f3088c2e685c084d309e48d940d181e208dc7c482c704d202ec11b82c701a209ac122826f0d1200dc21382b5141a14fc50844279dd6350471283431dda0bf4790847e81a33e24196826f0d1200dc13c8f0301a205c615980b681a300dc13c832d006206ec1c980d105ae05c213cc49904f234121f7c54107462462163c237017606ec18582371f12133c2868fc71e2600443468ccd01760b1c1f783a3073a0d2434f891904c231742bf852f0646087446043ef817608dc666868d1e260044267850d058e3f1c8e4826b04de42442bf825f0a5e0c8c15982b501a608741f742c7858e308a168c575084d08de7a88f890b220b4411b45cd9b5a08f472942378b1e08da24cc21f043a34fa13cc223043a388a11bc2370b223e242bb80bb093214bc2bf8279043a3ebc191cd930646051c11e8dc884f3442c13c44998b223e241d0832d046e15dc05d8c190d3e09e425e891884f3349470a8eab1b0a3a3c1108278846f08dc05d80310b223e241d781bb019a12642598fef232e05c22e0ceeb044635022d8cecb160224022d5cd9112d643822bfcd4119ce08f4687452f9c0a389411e8d62884f034c12f416f901e211c14b8838819b0ebc15991f6817705bc7c480cd01760b4619685ab093105be21380cd02de02ec1d783a105a2340c31589130142127e24f84e799b6088c10e8d6685a302ec0668f890b1e109c0b78baf09ce340c1dc849f0b6608f416844e782de340c05d80cd1f120e841968c19175e163c213816f09ce0acc3d884f59dea316a273c58f1f120ebc25e87b11dea127c436809d12be25f44bc915f114d12f6131849d85562f12213c0bb046f00c41d7858907422d9c05b80b5056601fc213423584a63fb415582371d4208d224ccb370659109e12f8fec87730ee43d843ef918e203c44f88cd0a3e230a154cc791d25086e1b580b482df17c4066c591017703342f8821b0afe02ec0b780cd0be2086c7c482a90773269c13242a98f6209bc5d7828104fe173409b8fab0659086e06685f11f1216c2066c68d019a1c74165821b056a0aac16c8f891e26133c8e480130a1a139427381cf1f0a) (ReplayFast.packedGroup 6 0x15dc77a918f01760e6c197810b053726dc4d289b310660a6c4d744278176463c085c10b189d06fe1d789b3106607940df423984c6007c04182b304721f2c1fac34f056a11c21f3ca8904522b5a00fc3a1003e2492196cea31c26088469142e39d7238641108d2c803f020c2c88269075e15dc131801f07360e8418983e7097a0e2415982b505560b8c1d28299065a25f44398b49211a078437c43a593e620ec4fc89450a3e27fa1c4cc4f0e4e0a943ad872d1e2a0fd421383a5047a0e22213c225047a16ca1fac49f1b12444c6bf43f3844a16cc1f7c23d093d06fe1cd83af136e26cc45b8833135e24fc06281be87cf26b446a8a5314ae293442783a780be199464042558d3e1ec45d7841883db09540f6835d1be10e267218e3b0712380a1d2ceb71d2a385c1c4c2a50491095674a8eb306a23a92041c59300a6020c20c40cd96ce033a041c05305960ebc0668fed0ae20e8405b90e50106033e12f8031019d020e041825502220f9c0cc43878eb612843a84347875e15dc46e87ed0fd6238c4688c8911420c2c4f3429f8f620a7c7f6432d95523ee45768f9b04523372191c1d710390c2e0f281db10190b8e453891b102e245428f890e85933da473342a78a8617f4661429f999209fa14dc6650ad10a164e189e31092281424a8a1a84d30fe4029425d810a02d2112cd2b1c2e088475b41ed9d220d5c745419b9d2a3a441b18d7c82171c9c15282f30e5a3c5427f84df03363572068cc4511b6083c14c8b0c814b02941498df6814b205414a881e80a709a47c48052811328dc8e6405382c602242f8805305c60eb41378805087607b41cc839f01a20a1405282b3056a0aac08589b5106622dc4db893f137226a40ee865b013e4262085c29b053a042c14c805f12ae42c404f8cec8217228447188d103ae027c8c940a581a2014c04483ad05c60e7c1cc828504de07b4402867f05ae09ac165832d1dea029405d89b0814b3d5c12c80a502160c641c3419b86c2385a083c9b5137214f44d64089863a058c0298107075a142c13782b5020e034402990dd0b8a022446c89b1051a28c2044c0d109e6014c08383ad0a1609bc1cf8399044a43742e285c303da148416b82cb1dea097422f819b011221fc1a3425d80a603441d6826512aa214c04f896a844b213c46a89ad14aa293452c805f03ba158c062865d1ff9041e1658053075a0e7c1cc83ab1e9a09ac0f68163020d044e52b89ad051e28ba083c4f301a209742568285020e09944d8829914dd041e083826512d608941b08112850b213c46a8a57135a09e652a85a11499097602988050cfe3334068850d1f8e138c27281cf132209e412f87e1038e2f7c142825d05070ee44d8425d81a23bd446a89ad096e097213cc805044e0a9c7c28ec512aa214c5278b450e0e28f2134c053075a08dc171826e81a303442f8816301a2142c02983ad04de091c1cf82b304ca25ac0fbc1f70146028441441f792ea027443640d182c6014c06882370b1e00cc13783a703ee19cc2ab4237900a053e2c7803281a3014c7a6823701a20a0c029814f184615fc191826911960d0c1d5839f071109a613c857e829f0a0c11b826901a2014c1d6814f12d609920a7c2b3029d09a61328fa312d5053e0a78da30bba0d0c2ef823d1ca9053e112814b029e08f467842379f1203441418237053e3fb41228253093209a4622429f846e3e24068828300a60ad425e849d048a094c24c82690c560e7c4fd423780a60b8c817828301a20c2c1718f8900a608dc02980d11f120c2c14182e3056a12741308253048a127c1cc8f3905920a7c5d783b885933bd482c82c8846f27d41d683991e723bd441f80a1046e0e2615a89fa846f36e411b8cec86170e7c02942e38756014a164cd8b1d2a3adc70b82811a55034614180530b2233341d6839f062a09bc1358f13099e472415580111f8e143411d825f09ca071c1fa826512d60a7c06883230afd0a7e8a980a11e6d0a0e02981ed848e03c4137867b074a07b2123d19b06fe201211bc5df029e232a029c16300a505c61d791f6827b04c459d85cb043102a6123884680a7007c02985f0803f04f40938053003e05c458f91a3006e09a47c482050d1209bc7f682351d1e00446c280d5048a38fc1d180a9073a442c1aa913f1d3d05c60b8801f136105c6029813d1f1209a4259832d09e23fbc6548127003e0a0c14d829d046e0b8c4758171053e0a6402f8a570d4234c214fc8e111aa13ec353429d90220a6442c429b91be0a6453f4283827a014c1348f89065a13c42598fef024e007c01b8eab1d1e1a246c28f5505c623ac14f8ec8827b014c2f8813c846f0be4183823709f60a6446e860311ad08de4708a6300be0774801412780a617c409341eb8fea26cc3fb8833127e26e44d481bb8ace05f2093c1270aee014c00f81bb163e349401b81eb04d23e2434482351d1e361471f858f0a923ab20f5c01f037626cc45b89b7197e26aa0ddc2b304c6049c1d78053003e3e2419680b904d226cc45b9155136e269449f8665037506fe1d7883307423eb44d68783013e16ea0ddc32d07360e8417c89af135a112c1c4412780a6007c09e8f8b229d02ee8c7849f18f2275c1b082211c2d014e14d8283017606ec11b91ad0d2a014c09381bf03963f445cc870c837f049c14185ab046d049e11b8283003e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c1af8eee8b7f0d8c1b08ecc8b77189450f45a9898616a222cc18f08b116a62ec85a88b6715e48734583987e160a2d8cc3f0b620774434432383aa0c8a2d8cc3f0b06241a2d5c4ad096a2e9c102458d9a6e34bc1ad8ce28b070794596458190de205c438811f10e515fe2cd85088afb0b2c30645738756458a2b4c09d1345159e5be8acb1dc62e0a2a7c2091861151647789028a8711d423c847b16ad14b684b852d169114be0348f348a5b425c4d1844b171d071e0dc81c702c1147e88b8d34897b0d3c28f43f1897a0fc2294c65d13ed0e262428388808300ac02042e589620b92292c1d70d9d140e16e85028a3f1884311450d87fe178a284c2dd0eb1141e1ae8c5689ff03e40ae414d8f4a0532272c91d169e32fc5a944bd852e2aca253c44d14d5127e7ae85011449125e29481108917027c4294487994a234a235c09f1359117e5868cad16f51116189842c86170784185443380d6129a0e4c0c30391109e14a828f10bd0f9624b868083870f941f181c287ef13147cf43e18b6e15f21bac5b907f604a41f0837518910f263318582872f24f422688b2871316b432f866917210d1e0f28500865b15942b189bc839f073c7bc42c987ee10ca154cc5f1415057e0af844507910a6e27d8580847305d421942159a7a1dba0f5c7bb21a907665b7848716f906861aa83611dc9049e0978fa882173e1c69b836319c502ee4c9809d1101020e10f82231a0d007e041801f0163105c029408381060ae405d40838b1e042c041801f02c60eac05d8fa903d22ae40d080b102560fe437282af05660e6c04983af0b120334044828b0dc208545874083803e058c1d583af01763ea40f4810b1572068405883f9030616442bb82b300622d9c76f8083010a07b416489e48217163c09383a100a6124c1fc810b003e02ec0f486e5011227f415781d9180a46fc15389c4824f049c029810b0876007c1d084930b3a0f9c11c8c00824f067c05d410b856602ea067c1d9139902ee2c7839b0756033c22f83a1017605c400f810b1f9227f2085c01f0f963ce41c440cf8742033c21d859108be0ebc02983f9017605c400f82b11f9202244fe81eb021631848de848b0efe1b344e29127128502ee05d845f02e216442bb805307f20e8414d858f0336124c1a340bb8b2205c4067845f0552127c1d7805307f20eac2c780bb147e0fd465681268553127c15480290ce218442bb834f0a9e08943938fed0eb609141cb872b0e5e3c7c7b38b950a8a16cc28984270659117e15a80ce85370ebc2bb846a819f163c067410b811202a404e8942819f0eac08580cf074205c40298fed07f2117c2b8801f073611c414d445f8e8226b21fac871013a25e21d2c5dd0bbe36ea085c0cf07360e8400f84711fda15c40b88591075e042c14dc7cb1e720a7a085c3a503ee127a067c05307f2007c13183a1021605c42c883af08e20e6c06783f50f960cbc14d849f1a120d8c1b08ecd043e38721facfc90225033e1d780cf09da0e941fa8a211092270c3ce8a1a819f12f406743f383ca1be2085c1710b220ebc2bb810b07e6014c0b88591075e0e841d5849f01760fe40fb87408217117c0cd810b074213b44d643f382e216441d7857708be066c1d083f308d726b4276810a87e716441f9445f80a60e8454643f38aee127c25e83f308bd0a2e5848ac505162dea1f3cfed0b12097a1c4cfed0b120a7a171c36708e10a7e2ce825e82df004c64b40b1816202b476f401f8756007a052c0a502dd0a761f183d4819f342424f823d053d007e00f86eb0596033a10ac6e1042a459c2a18f64842b2a2443383e708d62bca093c7a910cd03d607a8db6819f033c093846883d70a7424f41278b1e0b5c15582b5003e0acc13180cf0b220ebc33a82690aee44a404381710742049c10a81ea850b26ec4ec88ec842b0ebc15a82b307360a14238821507490a161d782b309da0ad41cd8471050a2e12093c59104d2127c684829f047a13941b18361001611c47688ecd01ea3872067c58f07420ebc00f85911d86049c7f680cf04d215dc17180bb068f08e41a342e38b22007c1d78675024e44a46f340cfa1ca1e8406742c985c6089415486170fca0a9416441278b1e049c16b82ab056a007c15982630b2219d42bb9129010e05c41d0831308e2066c1c48a4e89db14bc4a2809d1075139e41a8838891b079424644e5875e15dc51781eb051a2352271c3611a65133603f8bea892b0d8424a42c985920bd225bc8431042212473488368967275c67044a1813a228c4ae88a5052225ba085c10b1b1112664268cad10ad1256014915088bf02ec11282a90b6600a428a9150884f3d3c835429f99fe088c10e8e0684ab213442c82971021042e6708d7d004a357426f8d890ea235f200fc58f003d020e7488eb51bbe11cc72f401f803e09540858589053d007e12a810b003e020c2c882690aee109a0cdc19b08be0d7c1b08eb288bf362c1ae8d86884f02ec1a3c42723450956085801f069e020c134823907363ce412a429d8142028c41586e1104508e61a78ef5037f0e6c79c410b803e020c2c8826904c608e4085834705660e6c1d7829d037e14bc142c3f5056a0aac14243f58a862aec6da434787ea007a14ec34f075e139c22f829d056a0aac1a3809f0532255a22fc0a1014620bc14c880c87eb0acc1fa410b875e) (q (ReplayFast.packedGroup 6 0x746ad40558b1e38040008cfd1f1237b42bb8548803b163c7008f891bda000467e802502020ebc2bb868d0d1200c46ff84ad06221d4412484dd1b8637bc02a8f0301723d54394801c87db3e246f6800119fa16446ff858f1c02132401281010aee08d46e18e7d049209141b085d71ab50bd61b282f6820304040008cfd019b088c6f2401d875e43942b8801d019904062c88dfe803b094c6e683af000233f405b90e518963e2434680311bda37fc00e8b97010a1cac6f98f2b15b237941d5841b19720ae411182f51bf500061958dff005e3f14700800101e63e241358ded048a0ca40808df91ab61f14395872d1e3e3c545ca8dcd046a370c5fa8de482033e2419480f90202370a000c02f1f8a38041d7831f1bda0004188c36106a6356c13bc21b1be500060178fc51c020cac6ff84c10aee0c7c6f680011b9a08d46e184df1bca087c3a88c510d421e542eb8f0d048a3c92000cde5062200040178fc51c020cac6ff84c10aee0c7c6f6845f005e3f14700832b1bfe13042bb8dd507da03e46e1821f04ee3f521f6c32b07da37fa188c02f1f8a38041958dff098215dc18f8ded08be0ebc6f28f8d06220fb626e83171bdd0c4618f8ded065637fc0178fc51c0213043ad872d1e2a15dc3e884ad18261d4427e821f0bbe370c6fc804b07da056c188445f8a2a356c350823d2231110e7fa8d5a84bb00b412e410181e600b410d8df31bda37e46f28f131f8a37fc70084df043e177c1a983f681f31a2425680f1062203e4194816101d207c449880b6801b379416d8059004a2e5c05780530e561cd46e18f271e5608d46e681ff15b201f420d83131bde137401f8305020200341e8863f1be908363958f0d004a137c01e8221049215dc8ed820c80e300c4038443f807e1a1c87a427f818a149210dc085043504de09b827e852310fc46689d50522288221fc43f121624f221fc299051e23da1f3c3e704dd074e01581d2861b01b419d42f585ea286c22189f885eb10f421f42ef8bd2179c5fe424195a228cc5668a83155e197429f85fd04520902126c2ab15d906be2b2853f035d0906318821f04821bec12641999f2e0e341de414d9e96053439840b39f12007a028c0511b8e117c7248e3d1c9e051c0e28e3480a303cc686403b8626014a005c00b1f1239d2005c1991a3e3994005822301ce3a12005c2ef1d0e02cc6bd800b0992066468f877b0e6a1a8c0288e771cca00ec6ea40518332347c73280511c1e0bbc74380b31af6002c18783151cea02bc74240518332347c0598d7b05de3a1c02a8f0309e23d54186838300a20c3c73c8e750dbe1a6a0ccc199174a3a120ccc2ef1d0e130401780b31af6002c7328f89040a39d425686ab0e561cb478f8f150332383c81e8235048a2e5471c419997ea0ca473f40b381e202cc0cc833a81670bbc74380311f121a2425880b3010a39e405b834f22ee38e40b78dd506f239d40158e8105ea1cac7958ad9083a106c1e68e7a83330e8401882ef1d0e399462a8cb9016a02dc6258b671d02021403f8199056639e41ab86891e2612b47f6857104be086407c827d162a2462177c2ef1fea35ea177cdd50b1e3e2473a86b917de347c7328147031e0d7c00186bd0e620bba35cc0331d011aae1738dd48d4f17f41e246a586d602da350c02b0052356a322c0df0c8a16c206dc1e301b516861328b3116422ccc43685a113e91a563bb875a8d030adc7a6467ba1ee1e8c5f146278ac6189a245c48b149d060615581808ce3158c2b28a988ca7194c2c782b90e19194e15986ee8c8f10542f8463588e23aca315c29305a5189e06281dd052e25b4311d1c10e4a1ad43a98f1901bd1836334900f1e15180e332865f150117fe2ff86691eb117fe50b8663143117ee03683af0a9e468421088de846701b41d78a5714aa235411989ac8bdf200c5474497a13e125a084c3cb02120582233c4670ae5041e4fd81068a9f01b41d784fb146a237c2a78a2a8bd712bc1a445cf87f243b40e58e1e8b5747ac82c458da1622d2429f8b4683df01b41d7888900da0ebc3db41cb8b861d8a058ce712082191a036c0b100da039e1938052816303cc05883ad02c60c6c1d780e703de0acc0b183f90dca04fc06781cb0dcd032663e80c8893b18d42f0446d84fe365c82340e781e6039c029445f87460bda030c03d00c10f96672858c870b01dc88640e781e6039a0e5c1cb1569039e07880e684af14f4536421d94720a3c54041cb9fc613ec22f40e78826072c07383af074610e2073c417039607bc1d1839d1e720574098812b157211b412b82611f120b2c07383f9075e08741c28bd307ca189c80a446d839612747f6443989a6450210ec43908da173a0e5c41303950236046834883970b2c1fc81ef075e1b940ae8ab906360e7419384170746072c07c8bb104b613bc77e82610bde0ebc77e839d132216ac2e741cb83de1b941d781cb0aae17ec1308471042a17ac10e45fb875e155c2f7c471019e066c60d41cb875e0ad435581ca8bd7066c3e58083065e280450589bf1292168c508421d9e2227d475880838106351410e8e288bc729ac3708a428b9f1f2c63945cda0f6173476a84c71da5173626084c31dad018603080251865172e2158cae834306841ad8ec08b8336546ab8dbb038a35da1bec4cb06f916fe2df8d951b720d746d945bf8b7e) (ReplayFast.packedGroup 6 0x59c3e283bb03a61854309872b0e6207540c287010f4a305c13990ef0242416c2dc87150e2e1c4c38481b30f2209ec0398511041508ce01581f4818f03c45b3407988e607140ea870104e605a460b859b01fa080401582db0fba031c15185150dba00e410484d91cdd00e601c80790d05031e2dc82c1024203f4100802b05b61c5438b87130e121f0c0d987910f1a444406384d90af21444125856a839305a430e87db1e021f6460480390365018e3808272807b2e5c39a86a30e563c3426f8221007a0bf45e183f721c20724031422984420922104d1f10f924442026c02f009a2f3a0fac37d172507be26981738a46163c1b4855482cf131c2d78fdd0f89046e2678c52819733ec68e8d4b08e634da043c1e10c190036043800d00da0eb41d780cb1266285c14c83a316820984553839d16b603c40798053056a0c9c18d855702ce3adc77a8d2b065e088408d40cb801a021c0b983a3075a03cc13083af0556014c15a83270aae059c06581a51382286c3e789dc834b0a6485d400d856a021c0b983a3073a03c40798261075e155c00681e11f5a10043c187af055606940fa81ef15262a1c1538aac83df3eb43be874d1e860ea411489df053207ba0facb2716c60a9c57041ef875241b4114832f15ba014c18d8ef4834b19940f78107034907be14d84fb0c1a15042f741cf9f5a1e043e184010cca30c42dc91f31dc50696196917e801b0aac1d1817303de0ebc043866501e6098403681a500a60acc1fc90ad091200343bf87830de61ebc121829b1161069603683af119222e446687cf1179021e043817307460eb4079826100da0ebc15982b50aae07bc02982ab06260c9c18d8471019642b47678d471d663b647778025098a43fa065c06d075e23fc49b88e90f9e24ca043c17307460e741d680f101e609841d7808705660ad42ab810700a60aac1fc828513c211c4154832d1b6a29a44f8408782e60e8c1ce83ad01e609841d780870556014c15a83270846032c1c481e103ea123c3be87831e861ebc0d28aab16c2363c57841a58ce206944938b4881972e2c5548b8f0f9e0932043c3a3075a09841d78087056a155c0b382b30556073c10a8634810f032c04341f5856614b2065c3a305660ad46a8408782e60e8c1ce83ad01e203cc13081f500da0ebc16280cb05660ad42ab8053064e102c155808708e2084c0418eb307de3902065c1e1019606945558ad316c20484146820918c61bf437f87090d3a09ec317848e81972d1c54a8b29157e3dec06590210f3d06962a086711a2105ce15a83ad073a0e8c1f6823300da0ebc06a895302e6238446e827711be0d4427d90ed234105ce1d683a3073a0fb44a98261075e11ac0b98a7b14fe078424e417388d60eb41d1839d07da254c079826100da05cc58d805282e70ebc2d6806d05060c240d2817303c226ca0b9c3af084229e45148173146511ae1d183af0aae0eb41ce83ed046603c407982612162041c0b382991f5a1df43a68053064e0c6c8c78ef509f60cbc530906d145510867d687830f5e1e043e1840105320ebc2a78421222218e41eb8a3486130c2424e8a2914be29f45198a7b1366032c32d8172861301b41d78a7f061211ac4da449d9a22127c200867088d70ebc2358a7914be28cc2b18e2c88d70ebc2fd849f0b7228d21f6c3a3073a0eb407880f304c20ebc15982b512aa155c02983f9064e102c18d82ab08e2040423583ed14aa294451d8a4d1446294c33481230fcd0fb63e5819b065e0fb40418423042511ae03683af11ba235446f8ef911c5117e29f85008887249c29f865d1ff10fb64dc89af134a26cc2d1895487bb088c67643d78cc636a21dac62d0939081e1038f290022004c25d438784ea305a0d0c1a106a60d5c1a7838705ee3b321c3c65503420d4c1ad82c71b29068629983871b4a19540d043878caa3b041ae8ee101e2167c32a8ec106ba067c7704351869e07bc03683af215d0b9625c82e48647077c31542418ce6090218cc5b1090a160a188c1db06450c0e260838685df3bcc7a4429d853a2f4a13bc8b700da20ca120c6072329086e0d587c6841b13b44aa846b106506be32e81ae83030acc0c041cf851a0902080c955094e29c2066c1e91e5902e607086b71e8d01ee1a883d6803b07948298644801b235448b88e5123606bc47d40018002014c7c48ded003a3804006834f06c20d746ad837f1bf501be01880f1043500361948cfd1f1237b400e8e0109920c9c189877b1bfe37bc39584dd007e3c9c1828303019a00747008f891bda13243bd872f1ece1cd4351872b004a0b6c60a8c110ea201bc03186990af615e42db80d5018a07740918c0b015e370c00680b90a262f5c03d82351b9901ee1ee807b0bf23dda05cc01d1c023e246f682db182237cc55885051b9a145403d400d803a38047c48ded09920b6c29b82351b9a08f41ee8d5b0b2a00c40068276803b0074221405580860ad4312862105720ac41378b9b076a073a021c2ef0c010076000805300860e8c021801d064e37fa00ec3691be60ddc6fd80551f1237b40008cfd003a304c2628b970e5608347958dc3046a09ac6e6825b0a3a10740068df50b760c62021c055000233f42698f891bda007402185550a1e148c1938df31bfe1314006405589a63e246f6801d069e0d542aa85231be500761f68dcd00aa))) (q (q (ReplayFast.packedGroup 6 0x163c0ba80930a660b54866863b08ee069c0d8863308ea1a042318b891ede22420bac58f06de155c22080b6816311ec23a83ab0736297a010c02119ae134c23a858f1fea05cc5f680b107320e741c9855702ea118c121802119ae02c41c984d302e632c47fa8bed06aa0bdc64341758c7611dc0d381b10c6611d459f8a77112238cc5c440b18042335c7fa8bed09a605cc2c7847b08ee02c41cf85730d0205d452e8b23014626120bac02119ae163c26981731fea2fb40588573073e32c45f78bbf08f611746658fb7000231a41ac8147121d02c623d847708ea2d6452f80b1164a155c0518463130d02c623d847514be11dc5ac84d306ee0e8c058887702ea02744c3402188f611d401082e719620e2c19b839f169d0cde01082e719620c3c643806f17da0d841c5847b1832310c11e8a4c85cf0eec64384c906a60cdc3a3872f05ce00021ddc30f0043327c0108bbf063e321c0108bbf00020f6c3958f2717e20eea1edc02b05eb1324179402188f611e401f83010e761d1c0108bed05ea0cdc0378cb085eb00845f680310902321a010c47b08f200fc1808f270e561cec3a38021225a32c41ea82f5190d0f5626486c682db11ec23c816c866f0d4c19b43bb8656334a1bec27d003d0db645686f118b50c8e48c8b111391061e00681871fd90c26725823d1da5014603a807700a10bbe1f282230343068436942b78af6426c7e6859b0d961b7426d85b284ef003c00b852e84d7078c8b9426987560c320f3c5d106f9061e1228086817b061c47380bd04d20ad455281e7056625641d58a9f030e239c043885d213a1e0c2ad8323144d09a65458293137d02f605e8277152102f605e8a8b056e25641358269153e021c42e818711ce197c22489bf00be3c1c51342b784d22a7c05e8a8b030e239c043885d0896027c15a8aa50cbe3c244df4269817a2a2c13482b5154909a6177808710ba03140c388e7073e0eac5488aa10cba14f486287b30d6a41cc4df40bd817a0e641d58a9706122a8205eca9f017a0db454d40bd830e239c043885d153e077405e85c308160adc54b839b154209a4552866f17ee1d8c08884f30ab90ade336808710ba061c15b88e684d33dac134436d810e061c473885d02460ff480689be8613021c42e824d073e2a4215bc0c5193626fa074c13101d1061e0f380bd0a16105c2f880bd810e21740f380bd03ca061a05ec0bd1516079c551808710ba0eac54f8a270cca0e841cd8a91152e0284834855b0f06123c2258449056d02f60f380bd030f0eac54f40bd817a239c65f8aa2817b021c42e81e3030e2a8c77987250d6a09dc5488743195a112c21e83fb12b22a7454d8175061202f44e38a2684ef0e840f3418783ce0eac54f808710ba061c5458a27056a0acc1558aa512b22a1404e8276830f061c5514323980626fa177c399152d0ade4ac826b856e2a92134c3931521079e043826a830f0a544df4087810e0c8c0c3806d118a077c1d78a0d074627d4791839d1401061e191808700da0db41d681e7030e09a45be853f073a41745a74269830e021c191836d04d20e747ca8c8f196a0e8c5904269875e15041d19058830f0bbc036808706460db41d680f3074609a42a083bd07760e740c343bb91e20a4c1dd8928830f079c335918d23821c942b1869d16962d3c0c3891c877b102c0294269810e0eb4079806d165e2444149826919590bbe036808706460db41d681e7075e0b3406882ef0e461ebc03683a3073a13942b18f0b234e2cca1b6c3ad075e021c036892b05262de46568fd9160e0ef41b68b80877b0ebc7b983a316610eee2e291e507f21b820f3c1e703be24a2191c08713620eb41d78a6d0cd601b446c83230e4a1a740ef829314d60ef41dd8a70877b01b41d7839d14d629b452d8cad185213cc2e743bb9e5e0e8c52743a98cba433a130c04f0659021e1d6808704c200341d483bb073a2bfc036820f075e2c2c58481e10ac6415c1d18af48777003452143a980da0eb4582839d06da2bfc1d183a8876b14fc68843a9875e2c2c2b18b0f00da083c58481e107d62bd2043c00d073a27a41d683af16162bfc2e9806d041e405c0438b0884c32c341308aa2858b0e6450041358b8615d47a28307085a04d416291e8820b35bc6c18d7f020a35721c7c9630942204a165cd851aa636b46d88d63037a35ca0adca01141a27a4822883e81db12bc102408181da01fc040815b190909e646a8a5704f2213a021c2cb00850156165805483330b2c0cc437d8596125a0e1c2cb03850a76165829c86e30b2c38d434b85960d2a1b6c2cb1ce50d4616583bc81cb0b2c072432f85960f6a0adc2cb02b50cb61658b7486130b2c3c5404f8596013a099c2cb026500661658018858b0b2c1ea42c185960e3a153c2cb1e390446165811081570b2c055429b8596281a142c5d5178e0dc45bb4277889a076c84e8ea7203509360f18563018a188c69c40ef859607a4077424b80b2014a124c4d50fa1090e1fa8a5284173fb4006826a84130ed430c420783ee122c4aa41f587e2151449041b386da081a0c2c2db007e3b1a0a2c22108fd00e616d859b004603f41008473038a11f475f81f5028a0524395865b0e0200e460b827302d2082203cc4c70b36008c0fa847d1d7e1854309872b0e6a1cb4360807882cf0fec76d407380560b6c2cd80fd06c2) (ReplayFast.packedGroup 6 0x1417a87310f4a1cd4351872b1e4e1a346f0835d00de376c289835104820c0c2bc857b09922fe4029800106263dc48da82e71bb2128c2da859721e643ec3b2817485db1a3407c8338800b1a346f0800505da0a9216ac2b905a90d4688a8dd71bbe0d7426480010c2e36ac73384fb2031090630b80008313062412043399bc60c7c6eb83291bba0ce46a68dbf03fa3784176c3171bb2137418f8dd7098a0b6c0378ddb0a260d4c00082ed0e561b7419fc59b1b9d0ce66f084c50f8a1cc43d280010bb243bc6e74337848a082a18ec1b119410a5e53188d7052e2902180c11108523e0a15bc51f139d04c61d5897b026225a418082b512fd04c615b83ab026225dc4bd866b00da20940f189450ac60c544af8287231a2db46d087210442335218ac4150bea0cac33b42098cba0c543e182090bc21f5c31c8c34862b19743d687d521810c0633f839912e6158c3c9843b055625942fe844312a90ade1cc8972826325ec098806d104a103c17c82b723ce25ca15bc66b10161e5c3aa41b5836a1cfa133c94d128e20841a3894a835b07c483b40818b2206b476183af0742312c33a85f101e2020400f41ad863a0c6c2f841a98bda19042e2826682af0c5c01d4015822200541a5414383ca199402f8401053229d485481570c7a06b40d4814284bb0ca483b42438d664352010c021056d00e60108038807b008401e4079804201e20e4c021039101ce01080728483008484041cb804243a20d9c0210d5d06c60108696834f008436a417580421e3a0b6c04f043103c6320835081630e645904025898a0bca010c02108f611d41b982f6804306c407881a7004a00840b681b3066e05d40588021062a072c1898cc082eb02c40108c95039632720b6c0b10042301c0e58c0c81e303c40d881750162008423b847517a2320c63d8617048631c40b6877508aa060c352416d80423c9c0588c83036231ec1218c710c2e069c23d847708ea05b4636838b169e2d341208b54834f03c40d88175016200840d38bd1190631ec5d6824318e20dac12e424386ae474a0d3c1b1034e2edc60381b1004200ac18b8c9504860cac66241a781620084180802b03962ef419c80210056072c05881a706523302180c0b10602303219cc32b199d0c0601084cb06ba11443bc873105d903c618080f102ea0d52180c1b102ea0c0419c41cb8996072a180c02506010ce60788bd0866f05b47b1847c862b0c4c65e430181e20084265817501622fa45f081cb86ba1a5422841b18362067c2a681b182ea00845e88bc1005606c45ee81a717ca06cc1958ba0836711e423a8c93029210120d8c175005600841898bd504860c9c5f241758162008423c817503620c6c1938313065231b42e68c7f06b22eb20d8c175016206c47c48c82836305d4010847b08f206c40e58315063a0c7c64c8bb9007e0c0439e873b1e361d1c8968cab06ca0c748eb8cb703660cdc1b18cc4862b31fc187c32b00a5072e187831518fd06c60e5830f004205d40d885d908f611dc23c8475073a100c3b48f2b0eae44b48eb8c7118ea0e2c60c833718720d8c11e8c7b084a29720e5c02102ea06c42ec847b08f211d40e58c6d08061da47958757225a475c6458c8d06ca06cc19b83631929072e0d885d908f211d419c41b19f1231da0bac0b1004200a40e5833f02ea069c6608c9103620f520bac1cb02ea008401480b10746090c64e43a389962f9c014836107aa1cac3988f270ef22fc464583a308a232521d1c47708ea10942498367167d0cfe0e58029016200845c9872b1e4e0e7419b8361199e3274195816d17790cde23a833707322cba19bc47b1641072e0ba802109962f9c01480b108f611dc18a831317260cdc3988ccf19561de41b084510716072c66243378042132c5f38029016211ec23b8b93034e1cc46608ca30ef20d84228838b197a072e2128367164505d601080291ff602c465d83d50e563c9c0ba8c8d062a0c4c65b81a7196505d65f8816d196e0cac5d940b1804205d419f81cb0162163c1ce84cb08f22f3419b832706260ca45f28bd50eba2e8219bc47908ea134c21c8bdd0aaa2f242ee852308062f643b48f2b23bd02c61ce83370162148c2698554816311ec23a83af01620e6c1d58b25014221da19bc58f00420cfc0e584cb17ce0e742ab8611066e18a4653439d88f611d41b9c39f06df0e4c5a7433f863613440ba8021061e0c7419f817306dd0cfe18e830f06e6134423d847708f211d41ce8c9117aa326403b85d908061da43b58f2b0f72477c19f8c3b094a156430885a8873b0c7c23d8479073a2fc4180803f17710e761b9873d0e761db43a391df07760e741d18c40877730f41d1c58f08710e7623c84750bb2100a1b7c47908ea32ac6458ca30bb20ce632b8bf0839705d423d847917a2134c0e5832b062a2eb4636803f06021cec3a3836f069e0da419c8c7086df162c8a087851872477c63841cb86de31dc0ba8bd1004211ec63f85d903960e7c1cc84670be2298c4c580a31651072e23d8475039617c45ae8a7b112a0e4c0508b42839711ec23a83af07460e742ab854303962d721b7c02108f20c9c189832918fe31b45d684c306b31d7462c435581e62e820d3c47908ea069a19bc47708ea2fcc1af908485cf132c5c98f5b0e5a128c78b4243972606c67b18bf0834f10bc5c9417581e2)) (q (ReplayFast.packedGroup 6 0x6b40b0839f062e08147e9812b056a12c41e582070596041408581070b56087412b8112821735a46ac8d791b7206f46de408d801a07e4123823707563e24029830f0be200bc3e8839f07320064257808d04ca168434f8ef50296149a068c10b057204cc085814504d2049c21d89e9107e345c06883ab141a093416241338566042a093c34f075a054a085c10b1292113c508410b8216282c4a4843b075a3edc46282c5024e1044507883f03aa03141d58a0d0cc6158c71989b0824f20141d58399107e027c0ad410b869e31aa084c65f0436428a072c18b1015033e22681bb013a406a066c5511f85032622787868167192c21840ad821633a42718d468133020421d80f303d241dc1348183027e058c0748f89040a0c3c7e28fd3096217c408482b3057217340678005006e032420f800303b23a5c7468e931d2a384435d853905c216640fe8f92810301b40f4827701e60acc066801d04dd019685c8343006d013e2b88516807b3e2400f84f3003a15dc01e867d04c63ec42e681a900fe088c50785db009e0194000407f99c633bc66f8cd90bb6309a01ecf8900a600747f6857109e615dc2e6803d044601fc6cc80010056051c0408313009e01960328fa5222502067d383131b3d01fe11185770bb6126c3cd87990e661e9487787bf1ae100f62798ce319b233bc66f85db188e16f4507834f007a0f92027d0f91b3500760b882b91fea013c17b801d075e05c40278c4b0d1212b401880b500fe0acc61683e704320abc07c812700a612c425785930b1202140408577033e03940f68f5506fa2444088860f04720eac04c83b30b02017c6958d211a4e02b4696401d875e00c402780b500fe05c41598c2d07ce03e402983f918961a242568219024e164c2c480810126246458f80e506fa055c08884cd0bee0eac05283190fc601e400e86e120762c0a056c2a5038901e63368b16809f05c40ce8031075e3e3405682b30d123fb42568079009e0ca4059404f84b2013c0994079833a01e40a48052838b141c2528f70826309a4098414389f6050a0e1c5c705c9062e16e843e830b08f433d417b825e11b20bbc1c305350526075832e828303145a84119872e24d208bc18910b2028c41740ff8b1a295a07dc3f3213a06ac79f877e81b305dc7c840a783b6113429f83b50c6e0f1204cc3f90756307a03ec53d075101e60568704804b1314012405188ca3eda021c4ad096a084411f40418b320f4c1df403d8cea0c6c194801f01e2003c00b8033840a12bc75e40298ae215b42b78217231100260148f89008200cc0f78ef717de00140138009031e02647488e411a4e3ad40ff8f4b0e561cd436084cb05b600140bd8683030a045c74d831302910026014858f1f1207bc0208033001200140138ef7056a01e413780d500a2029a004c0330052134c00280270b1e3e2402081ef1dee2fbc50f90410aa6143c10280530086003c0098079007a0bfc0e980090eb603fc07e82190e5638c472c8e5b1eaa3cac1e7841b15b100f60138d211d263a5c7458e3b1cae130c16f807703fe166c07e8ff31efa09d410c8e108013001401382ff03a6002407d80fd02f634547048e6101b200f203cc005004e1aa435686bd0e6a046407e817b00162fcc72b4041829e00a2019c0290b1e00cc0148f8903de00146be8d871b0235ac6c6852b1e961cac795841d00fa147419e87310f4a1cd45e58d6f00820712014c02900f23e246be40798052362c6b5851503fe050403c8ce1062e011c6bf8d6f0afe001203cc7b5008e00a46c580791add05060148d6b1b122e940028ce1008e00e46b74029808e00a47c48c4e805300a43da8063899608ba014c0631cc6319c69587b50b3600a416d877101fa08cc23e8473184e0714395818b0cb6050438081c904e5018e5d28317049217346278005045e39147318e9d03fe166c75b84830a121cac1158062845f08f461b80731c6108a652383af109906ce8b3853d1e1d03ce0178162808b03cc4f74025808a41f4012417780d201ac0bb4189813e02844aa40378496349401b87d082e719043058609088d05be2f485e7002905260a381491d51054e4fa81458782282a072c0e5033a0dc2090c389092102a606281b2804302a42138020817324dc5c3851b171d01560b78f3d0a2d00d60f280b88043211c435828710c500160028021006a375a010c0211bc6001401980210b1e378a010c00500420b1c6a6402181ae37841b080290126132429982eb05b6001421d8bf902422e5c39587350e5e000478f8f0d0d5a3d9c02a82351b8a1ed40ff851500ea15241178e0b20c62f8c0eb802080ab016402a412199ea03cc06b83610052132429983d50e561cbc78f8f6702ea371411a833881af0cac07340559b7e007c19b82fc800b01546f180051a9a3e246eb802907aa1cc43d28ddf00020cfc34840558b1e035c6f08055061d035e00080051a9a134c0b98ddb00ee3e246eb8ddf17de33d48e787350d5a03643968f150e563c34262853306be2fe41148dbf04423fac5e1814521c2054c06b81210bb206245dd4229800a35345f78cf51f12375c6ef91cf0e56131426981731bb60b6c11a80531b8a07fc28e83131bb2373c26e906682a700a41148281178605148708565024217641e486c902a505d63748dd1172900167fa8ddf222a375c1768cf51bc6) (ReplayFast.packedGroup 6 0x10ec13f40c9859a027c10780cd03aa0aac02880cf013a14a4064839915bd032602882ab019a0b3404f820f03aa033c29f865d01921f6a067ca3d00fb0e7c036820700f9033615a82cd013e083c0288829133207744aa882907320e7c0728980819310ec290409f882e014c195811280bb029c5054051941a04944ca8187110601445bf80cd1702196c09585b9051e027c5b58129019e040c58580db17521c8439280d50e121f0c368908914da02740648cd1032a01740838f750bc1040e04f8b6b00a22dfc50680cd1702061c4418125132a201c084892b0282040a084c0cf08260422067c0cd02be2e0204fc0cd1702057c067892b00a22dfc506812b051e03345c0865b024a26540c3888303e610240848b0b01aa052404f806d0c0a01646d08130829341c40d5903700b21812084c125132a061c44182ab100a2ba4536843b02d202740a440cf824a26540c388830212052c0c38a0d01b62c2c09f80cd1702014409280cf1329052e092899514da061c50680db1616220c0eb8407100a10ec60186b10d9a406c081412b819a2e040288b7f141a04944ca81871106201c563812b1256036c58582ab15d205047aa8b6a828305a415f829900be196c0eb85b702460ffc7738331036e143418e86c309ee13e42d280c1018a1c440e585030a32416a095cac7019a2e040c38883024a26540958a6d013a057c0a0867f08761e4a0a0c125132a0aac574816900a22dfc0c3888303ae064c366877f1eaa2dac0b3814916f104ae563805116fe03345c0865b024a26540c38883161603540959071035640dc0af80590be904ae0928995030e220c084c09d14d903560928995089a113c5bc839f00d903360c3814a80a30144585812b01aa057a028c0d516f204944ca805120162e02028c187141a036c495810900da014420b80cd23c9042606a8b79024a26542258109028104ae15a8b80821303545bc8125132a061c44182b502122e0206ac41101aa04ac2f840d5882228340c3892b01b6003458540c9830e220c58582510e4a1ad40928995013a075c3e680d503560324036415f824a26545368187110603ec5bc4125824a0c34495412585662c2c0c38124819f061c441880710122de47ec80cf0205049606d8a0c80a304944ca818711060ad4585805116f219b421d846116e605ac3858a6c8293061c4418525018a05220a0cf95161504960c3844082070aac57440db9106036c0368125020602845364125824a2654441829303c61a045c0866105a61c9435a814102930e645a8412581b601b4441809f0249036e1a782cd01b5050602f81e31e8104c61ca8b50824b0a4c44181e3059e220c02f80dc8207017c1498b79039a3bca06dc88300be2c2c149806d03c60e7c5bc8ef30e4a1ad41c988831e822d4206acb0b01b60e540a040c9813e0322058c76111b1021e188830b15c901b60588fed048a021c13783ab13ea01b44888245010e21b402f8af50526077c5978ef30e4a1ad41cd817c81630ad45278b3501622cc406a8b2f020621b4824812482072cc459a8087056608540d782ab15b5035659a80d5075a21b206acb31149e01b448880d503ba0e641598b2101cb081c29440b180da27d413180bd07560ebc43680c31222017c59a8b2f056625d410a836d0f9a1acc246406d80da21b40588af501ca2cbc0818b35149e03ec092c2b312e9040e05882b515e90396036886d13ea0eac1348413166225d41cc81d7164203142b180e516660f5c3d986b5040e037a072c0530656191a058c06d10da03940a4810307562cc4788915d0161040e03682cd04de2cbc0728b3300da21b40f18149224a1c9435a82cd024a2cbc0728b3300da21b40f18149224a1c9434e83f9020504961cd812481cb0b3403689f5082e05ec07285c5062a152c8e1826d061a300412d815f042a181c5cc40e5859a01b40bf89f502f62af40b1861101ca2cbc77987250d6a105c036886d03c60b34092cb2102fa41a46008059012610ec782820681cb05ec036886d03c620041d5839902622cc4590866b231a03148ae82bd1b421c941358125025201743a9809501c9058e55e89f502f601b443681e3166a198416987210e4a1c243a9816307560e645988b2122ba202c6d0822105f205c20b1c06d10da078c4fa817b166a198416987250d6a105c1668b2f031601640b1839b164241a4600809308763c1410a418b80da21b40f189f502f62cd433082d30e4a1ad4166817d02ff0e6c137417d90da3d04590417b850e3f5c55e4171a1a6103c5954163a0160c344ba416184b214d40b6415b82fe0aea001c6c1000503ae1778ef4805b03ac016908f143900660e081b9038e00620a9c36b0721033e0eb817d1d4e033a07dc44d01f5052e15a826e829327d414a8b32828b40c438f86f3202104ce0358edf02c1049e093812b882e0c3a093c41700a63f5c7a98069024e0e340e3825e824f3ffc0cc4113865217c2015c17b21d500961948113024e01147178eed02563b5c000802b004a3aea095c127008a38bc1928ef100ca17c475d821f141d049e093832b000204fc83d8fdb0015049e18f8ed682270cac778410b889e3a62083c223044209ea082c4d30af903fe07f85db1a92051c6fe40ff8002051c6a540f3a16203fa046c413001b07e41d58237048e0034046865901e617c413481630a62)))) (q (q (q (ReplayFast.packedGroup 6 0x2041cd83a100da12f48d8831b06520e841cd850b003e03ac2e58260820b163c082422b8b1e1cda012c0251a95021e09f8086843b15cc05941dd8b1e41020d5c4ff003d04b633a80f080e7131c03940b383ea08e4096823f06260da41bb865303560a142c382bb05b208ac05982c88357163c028821d025a3d540fa8239025a102c11f8393081a0dec12380090ca607741328087035508ae2c783e3020906ae0fa8239025a102c11f8393065210341bd824700120ddc1fc86530a66099402780bb031a14048d085db035508760fa83f9047e163c2998a6d072608ca0facbef00a504b611c858f09a641048ba87df17de087402981f503e216740ae8057025a086412f820a8357163c29982110c3e29944c681ab11ea2d8a0fac0350831077629981dd0dae08ac36c81f4849701fc1218d5680ff088c03f42498b1e287c12785530a464482123c58f0fbd090e6ca8d771b1216f46dd424181aa01b211fc58f0aae08e615a821c846f24ec1d28bb482c7045c4ba8a57013a058a119c1b914d60d1c52d422f8b860ba20d3cd3b063e0682061c2c30186069a0c3c1890a362dba04cc187013104060c381008193061c0644019830e006203ec18700f900d60c38034810f061c043409b830e026a093c187024d045e0c3811682eb061c0ba418d830e063202ac18700a908b60c382668457061c1c740bb830e02ea114c18704f1081e0c38206841b061c1064221830e0f9a10ec1870ddd086e0c38310842f061c25b4211830e0c2a010c187004107fe0c384e683f7061c24c41f7830e3e6a0f9c18703ed02960c380a483df061c76e41eb830e2c620f1c18723c1077e0c3917683bb061c40941db830e3e320e9c187067507360c38fbe8397061c6d141c9830e07ea0e2c187103107060c387e8837b061c41941bb830e20820dcc18710a506de0c3885a835f061c42c41ad830e212a0d5c18710f5067e0c38850833b061c43a419b830e21e20ccc18710ed06560c388948327061c414418b830e20fa0c4c187110d06160c3886082ff061c442417d830e21920bdc1871df505c60c3887c82d7061c4454167830e224a0b1c18710e5057e0c3884282b3061c4404151830e21520a5c187109105260c3889c8283061c4164135830e20ba098c187105504ae0c388988253061c44d4125830e209a089c1871061040e0c383b081d3061c42740e1830e225a05bc187111d02d65b282991245028e0c3826e8133045c276818901460a54411408187420ebc15c80b680f304bc0258fa8809f35546c3814719d1012e02780ef05660eac025807903d229ec5228667075e215c02c8329073641dc52f828b1b4101e61d58a7b148a199c1d78059184a0e6c081404b809e03bc15983af0096216403c825510220ca40704079875e013c077804b0aee0acc11481e900f209743424079995a1d0c1fc843b0101012e194839b0132013c077804b05660eac02c8079175e1f4c01b82b9052e180c6404079809e03bc159805912c600dc03c80b503ca41d47a040b591a629247718a2c80f3298c20088d6809f013c159804b00f22ebc07787b1081a03a2027c04f065200da027c2b31fda0ebc03c83f901d2321476e804b175e0acc07787b10b1e0e6c1d5802f009e0e8418f80b51e7213d203cc0790652026203cc0ef0756106419a8037057203bc15983ab07420c8c1d7831900b21f8c03c84910f0602942ad864881df142c089404b8566012c7f68259008a04940ac806b01dd049604c804482133a0c11e8e36820f372c6ab823d1bf9040e52288571b42297a080c437204a0bea072c0d101421382070c401006d036e4d9853f1435025e04b8e211a0501d603a907f172903560cd81ef0a55033e29e8449233d033600b8011179d032649b805f112d02fe2b186630b0902c60c78004813f063c0c2409b84de00d603e803514d601f4159803501760324166809f041e021c02882b516fa14fc04d852906dd026e05b821508e2155c6da40358cf2026c2e1803507f20c3c2f94035813e026c0288679059a083c03e82b3019202fc01a866921aa1e0c2ad8c8101ba02740588980817f01641de40b180a2032486a87830ab60acc06e8393040d00d601a80bd0cd202c405f90d519021e0c52d855b01ba25541c9848a817f170c1fc91e50be604d408084f30e32296a01ac5c30aca030c05f83f923ca17cc279915b006a017c15440bfa2b213cc894409b819201f4166809f041e0acc0438051013602f406780cd017d033e33489491e6207aa05fc9b10cd21eec70f90d481370324028866900fa0b3404f820f0566021c33c8245013625544d88a671c3e02c43ff87fd024643542a38c810f021df43c1828d14b61b14388855b146215d40a880e105560744087810d035602fc0608a3d0bee1a3c34582a105461c0c3768271094a08b204dc0c900a219a403e82cd013e083c15980870cf203343f887f31292263c798805f024643542a38c810f021df43c1828d13021b14388855b12c215d40a880e101ba0aac0e881ab017e030404d89670bee30ac07e82a0819b032402888f501920acc03e82cd013e083c02882b520920aa46a782431805032642982b3105201f444082b5110e029c028407d85660ad4166809f041e014415580cd03aa0324443807d10c9032606682ab056a03245388aeb013a05a41cc852116aa) (ReplayFast.packedGroup 6 0x17c45378027001a02445bd817f132e03ec15a8b82802f10b400b40e591ea2542033c05116aa2df436d818880071cd4033809d000501f61c98a02800f001c03e4035800e00d2028c00700a1026e003809a81b3001c50640d5800e03ca063c00714d9030e00381208163001c11640ad800e08a2052c007032d028e00385fe813f001c2d54099800e16b204bc0072391024600381d2811f001c5ad4089800e05aa03cc00702cd01ae003814080d3001c095404b800e04a2024c007131100f60038b8a8073001c4d04033800e267a016c007171900a6003820a804f001c051401f84fa419200ec0c520e5006e5408569029100660038102802f001c1bc8102800f0e840368017003a163c00c8ef50636001c0294019802e001c00c801b04463e2402983f9003e13cc1d5839b003a163c2c987ef0bb6283c20b8b150352171413188cf056e0a2407281fe8037005c7c4801d0b1e16440d04019802e163c00e800705ee0f92003c00700da0114194832b063e012c02c80170be20062003c06b00363fb4194832b063e012c02c8017003a009c06c8007024e024403680191fa60ac45ce40078652009c00d8fed06560c7c0258059002e08c412984331f9203dc077801913fa04fc19580590b1e001c002872713a5009e00d8fed00960ca4195831f00b2005c2f8802704a601b400cc01d0b1e3bd40d3869f0bbe283c08b821f0031009e00d83290096071c15d86110b260e6c195831f00b2005c00e858f044201b477a81a70d3e12f42ef81550fde09d42938fdf0322391a00dc06d056a0c7c02583ab002e00742c78692803335846b483531abd005e1cd80d71f1200b400f8029068a006c0298033002e00741d5801921be00e401382b3086a0fa40b98b1f0481009e7c4801d0b1e15dc4aa80270b7e02b406a820d007900e6303822a80333e24016801f0052014c2c983ab07f2005c229801908e20ad42f14019803e05941598039009200640e888ce8093014c1fc8073234607ec02f8486807307a40d540338b260a7200dc013003617ac102402d802e0074025832901de29bc010c207046d005e01080ef1f120084029801f005200ac0168017025900b6019802100a63e2400f80290056003c096402b89d23c4c267801102dd00860248053064e01240df802b1f120074004858f005a060c01c80690042028401e4021814a01e40104069923201e44fe4039803a163c2e6810700720c2403480779caa08f4778406988e6107c0a38d1a807333ac0a385c0805b3e2400e858f005a00f46758d6d1b2a355c6dd80391aed01260df801d001200ac025802d06560e6c19483ab068a08dc0ad8607045610ec327402b875606fc00e800904c6164415a858f1f120acc01587d106522ffc238821503e635d406080f51ac900ae1318f890cfa0eac2c88053003e084c16b81a900562c6a016c09900d9009e3fd80c280332c7c03c8088800f01cc05880070032031c08e81de803300141948037062e3a24017806f0d1203e400e84b101460064708820b1d2e0034168825f07b2040c328864d1d1a0de401683c6800f02c403980071afa0ca401b832b1d263a5c2f885d902c6012c0e9400780e602c46be811d004e001c0228e1107420e7c19481f51d2a00dc18b8e8906563a4c0178bcf019a07bc0248097014601a41e88139045e070c22b8fd9079a1cec27d841b0e8e172403b8e9105c63a2a034c037006a0cd2020c651071a03aa003c11d073e35f419481f5062e3a241958069000e04cc0f883a122ad001e6be8e931d2a130426e82dd006e006c0478e8b0702144c237841b00ee1d243a287471e361ce404f8e8d07a60c1474b80070081027e1e58e570b2a0804255408f86ce0d041428e9080d301a41d0832903ea3a5418b8e8907a2460c09e84eb0b8e384422b873b0e8e023c00d83cd08360d0403b8e8a804f01cc058811d07420e7c6be832b065200dc18b85f1025e009c230809f230613ac04786430ca2006c160409f82f6068c04e8c7c811f0ca409981f10145009e097832b0652184408e834f1afa3a4c0fa8e9509823a441c080ed011e38ec0028027013d03b6034832b065217c41c9839f006e00bc219814f01da0d320a7c179076e0f0c002818f034504be19583290be20e7c0fa8037062e00bc19a80cd03de04e40e182e9079a190c3259034823b0e840e940eb85d20cd2058c31f00e701cc7c48d2080ef0d6c1c2407380e634ac0a78d271a5a01cc69580eb01160dec67083691a4601dc1a784cb048e00240588bba81d734b469380731a5602cc24282eb0c2203ac67080d517e61cc43bc8459000903ae03982d51a5501ce1758d2d000a34845d5811d19c203ac11380731a290476690811d069e0d741bf8d26823b04bc346811c825f00c40028d211a5a3d2c395870103b6007410280a3095a0b5c0b683871a2904766808d2909be07f469084c905b601bc1528d231a5a144c861872b0dba166c68a40eb9a5a00146708d0b0a2a08f429984b31a423d2c24a872b0aee3c7c19b8b948187294c52c80e90ff2418451d402b825e00ac0ae40ad815a088c06a40c18b7e01b204ac261174614d203ac44d1fee1dfc3d386cd0efa1c443c4865f057e187486b8169203617f46d380950c36166c08e80c30362030403a4081856a105c15c81c907f202cc337831b064e24142348ab50136)) (q (ReplayFast.packedGroup 6 0x248200bc00702fe001c50780290652027402f80731f1200146718f7f19be311c6774015802a005c20982b3065201cc4a488ab00be064a00bc413000e0084159802b002e252414c88aa802f000c1948a0f006604d4459853f00be002419080ca802b0acc4c9400f85660fe4205840d080e003c00a80170262252c04c801980be010200bc0510566003c0c983f90566102c203800f081a005400b83070706000c00090d50e9e1e0c2ad839312ea41bc19380a10a8236746b48db90ebe037200bc0870052005c06c803300920e9c0354017802e251c4c581430249005e88e877d0e9a09141e88001002e283c0dd880b14e630c45d78940802f44743c1855b0c1a007409a4015806e014445788b30726084444f860d1151003e206800f04c9004e062904a801f103420583f9001e00540098051014e005c15a8a10802f01440a181cf0309004e0098050802b00045d74013941e19a456481cd134e44c2007c407081a102c1fc821b000201445bd81590cc6282c02f84fb22922ebc562400b80020b447d08444800b00c4000809100aa1934037854d020241bc1cf834f000a00ec18d868d001a000c3b982850106003c005400580760014189849300de005a002c031000200140488054800b01bc01d8313085a0c6c00181ed000a010401183f90d1a024c028801300da14fc1cf877300cd004e02082450006000474a8e171d6e131460e82f2801f036429f80db01ca052a005c003000238ac7778eb31d9e02bc6a340098006000468482248007008410e40018006008401380290cfe07e412c800101163f14269810503ba003c008801304323d5413e80ab0302116c12440018006009c0fc867f000e0294014825904b63e2411a8021003e005401d8c650012011c24982b300020e040b180d51b7900267c480150006007c01d8c65004e001c05285cd046a002408380710486002c0318eb680173d2c3978f670e563c7c2de8e8302ea38da004c03b0006009c0038f89046a0034010801f002a124c004800b0702176c06a83dd141d002e7c480150006007c01d8027000e08d424980090702176c15981628007007c0598019069e08d401382d905ae0ad4159800d1f1200ec014825b04b2002406b8001006a02cc5078003009e088c0058cee800702cc00182230016337c6718c4719b1002e05981f701da006c053853f0195000e0838071048616f40a680ed0a7e3a0a000c0010bb6041c03882430b7a0422000c5cd001a000400580fd009e01740018cef181e2b0a001c5cd047a03fc0128ed70446000c5cb405d9c9a344c0a3833302ee3942027c0771b7500ee00680528033055c00a8019085a00a200fc02705ae00c40ed8027058e007c006802904b2096c1558689096212bc25f84ad1fea1a347c48093002a02ac159816102da04ec13e81e3084600ec03a82d9056a044430780e30766014c1fc839f010a0104027807f00d2032402f821100ba248a034ca0f119a286c08f8a14809f0014011804f01b2028c29f8ea51d6e3acc74e8e95211601ea027c04f00be1b9c028853f09f60464759404f838a021c02781990336047c0ce404f80d2022402780788113047c306808880d301a422f8194810b0214046808f038a021c14c8069032a117c0cd408f812a027c07d8b57123e2d7428d808e813f22a414c898a812b025404c821109ae030a04cc8af0532266a04ac21b0a520142046c0d9141e14fc07f82170162231c85288c2810b00ac10d807f010a036450286db1435021602e80b480ff03840e28149023e02da02ec0c501be156c3c180c3017200b2015c3df12a1005600a836b001a039c01382b5004e00d40068f89004e00ac00a82d905ae014c28282b3055601fc1fc8009069e0e4c02e8ab9012a17dc042818900ce02744cc408580a214fc042824b031a02ec14783c512c102164ed89490d4e282a02ec05105220ee402e894880ff3d5402b841880e30c24121404f8a7e0692015c39f0029007e159906e802b00a412d8015061e00ac052401580e200a412c825b004e3e240068091002a081425684af05ae0b6415a82ab003e1f04055816d04fa0c0200fc23f040e027c060806d048201fc6da40158022003c03880910052096c013800d047e0b64078801500ae023419682b509520854103809f1b69005601b802705b20034014825b00e2024416b801104b23e2411f8505010a080c00f80990086005413e80ab08560024060820700da013c03fc07f01a10266008800f043212d41cc8348803f004c0088181069602ac277801e810b00dc006805300e2106415a821508e23d54120804f07720832038c08500e100de01b891080eb15d406981528073256c4ce874f0071019601b91ee80b31974227810b0f661f648154037812200da026c04d021a39aa026cff70efe1b340f28075021e3f32022c5b9051e13ec2f24041801a01ca01bc05111b222ac0a2820e805f02b44d64021856a009a006c0eb174a0ca4048800d20de0082006c091065203ac5d28027001a07d403285f100b200bc0e381f1056a02641c981b5054e014401b853f031226640ec809d00cd00de0dc8c7d14b63204535402f865203ac5d28027001a00a40178205095e07d403285f100b2011402680cd03de2f3c15a82ab047604dc28b804104ca00dc02885670a7e331a076c033013a01a2075c329174a) (ReplayFast.packedGroup 4 0x64c3e781e5017a14040058980800f14fc8248e6902f900160008485001e00d420c40038072044a000c015000e000400180350079000e00a8007000200441948005000614fc19380088023075c10d84170329000e0008015000e000c15a8937082e2e3a001c001002a001c014800f00220aac00580028023065404080e08007027415a8b8715de2d7c0918002800b000400a80070052003c507815f142607ac00b8417013a286c4638123055a002c4ee8a0300070afc0b480a8800300540038013000203640f580168003004c00a8019000e003c19480510ba600a4000853f09f63e24002800300120a3c789809702360b6415580110086079c14f88f2800714fc0018001008208242d38d8b1d2a385c04e8060802700540038013056a00b2009c01b09f600540038029056a038404e81d7003e2d7c009801c803f0aac005401d817e2d7a00dc015000e3eca00cc5d3002a001c0079134802f14fc0af809d00b214a403e89f8800f003c1fc8007002e075400c80510036062c04e85290589006e29f865b09f60a6410480410b4e169402f805b02e207043b383e10ac6157c2b085028033005c00380210036036402582990031006e00b80070042003c0c38a10802f104c03240078826001c01082b3002e0714028893d006e072c0eb85290726))) (q (q (ReplayFast.packedGroup 3 0xe00180911291000e0108003000226e2001c0070006057c06c80a70379000e0038027118a036400089b30fea1fdc001916e800f001c01d4001801a0004029400b83ca07840e24009818e2374470860d11ad001e2088407082600041cf8037018e0e6401080070012002c29e8a43163e045452d400b818e06dc5258a810c4e2992004c0c704ca29bc53381b90a3626c2003c399073e00ba002c5630e95000e0b4865d089a0132000c02705560ad40288001000a105c003800303120fe43a7809d0012002c05e4009890a019a001c48505660fe408989a30006079400589510c1a2632003c2b307f2014429f800712ce) (ReplayFast.packedGroup 2 0x6bc05981c500160694306853d033e0e4c0744003801a0fe406390d50f021f0c00180111362001454080451471001606390d50f061ebc3c087c3001e033c0028009008a28c2004c01314ad000e1fc81e500060024001805f00e62c6c1414009806e0e4c00440138726298a008c027001a015a007c9cb018d)) (q (ReplayFast.packedGroup 1 0xe01d8027056a29ac1fc80c701663e2404d8003037a06dc0d784fb000a04fc008840d035a0544147837500823adc0d98e93007e14ec1784005818e) (ReplayFast.packedGroup 0 0xe0004001830f064e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25051 : (runProg 6 (evenMask 217) (s25051,get4 s25051 0) p25051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h82 h84 h88 h90 h94 h100 h104 h106
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u92 := (R u94 (R u90 (R u82 Z1325 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u122 := (R u94 (R u90 (R u82 Z1332 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4593 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2261,(R Z6140 u74 74),Z2261,Z2261⟩,⟨(R u63 Z3140 63),(R (R Z7172 u74 74) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4885 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5417 u86 86),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6560,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3316,(R (R Z7629 u89 89) u122 122),Z3316,Z3316⟩⟩,⟨⟨(R u1 Z423 1),Z5003,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1787 u36 36),Z5730,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6767 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3553⟩,⟨⟨Z669,(R (R Z5165 u42 42) u106 106),Z669,Z669⟩,⟨Z1975,(R (R Z5851 u42 42) u106 106),Z1975,Z1975⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6974 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4751 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5312 u84 84),Z980,Z980⟩,⟨Z2318,(R Z6248 u92 92),Z2318,Z2318⟩,⟨(R u94 Z3212 94),Z7360,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z263,(R Z4905 u86 86),Z263,Z263⟩,⟨(R Z1470 u30 30),(R (R Z5491 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2514 49),(R Z6600 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R Z7663 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z518 15),Z5034,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1858 100),(R (R Z5789 u42 42) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2731 113),(R Z6819 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3616⟩,⟨⟨(R Z719 u74 74),Z5191,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5955,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u113 Z2952 113),Z7011,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4778 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R Z5365 u86 86),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2352,Z6339,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7430 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4928 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5625 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6683,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7745,Z3420,Z3420⟩⟩,⟨⟨Z567,(R Z5060 u84 84),Z567,Z567⟩,⟨Z1906,Z5811,Z1906,Z1906⟩,⟨Z2769,Z6876,Z2769,Z2769⟩,Z3651⟩,⟨⟨(R u79 Z748 79),(R Z5218 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2108 u42 42),(R Z6031 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R Z7063 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3858⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4831 u42 42) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1216 88),(R Z5394 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2382,(R Z6474 u92 92),Z2382,Z2382⟩,⟨(R u63 Z3268 63),(R (R Z7575 u89 89) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4950 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5684,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6719 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7812,Z3498,Z3498⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z5120 u42 42) u106 106),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1943,Z5835,Z1943,Z1943⟩,⟨(R u63 Z2811 63),Z6924,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3716⟩,⟨⟨(R u15 Z765 15),(R Z5256 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2214,Z6087,Z2214,Z2214⟩,⟨Z3093,(R (R Z7115 u74 74) u92 92),Z3093,Z3093⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4663 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R (R Z5293 u42 42) u84 84) u106 106),Z922,Z922⟩,⟨Z2275,(R Z6156 u74 74),Z2275,Z2275⟩,⟨(R u127 Z3162 127),(R (R Z7320 u89 89) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4890,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,Z5455,Z1400,Z1400⟩,⟨(R Z2475 u40 40),(R Z6568 u122 122),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3320,(R Z7643 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),Z5009,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u100 Z1799 100),(R (R Z5734 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),Z6777,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3575⟩,⟨⟨Z680,Z5169,Z680,Z680⟩,⟨(R Z2002 u40 40),Z5863,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6979 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4761 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z5323 u86 86),Z1025,Z1025⟩,⟨Z2329,Z6264,Z2329,Z2329⟩,⟨(R u94 Z3223 94),Z7392,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z270,Z4913,Z270,Z270⟩,⟨(R Z1499 u89 89),Z5504,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u49 Z2522 49),Z6616,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3376,(R Z7678 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5038 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5794,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2739 113),(R Z6826 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨(R u15 Z731 15),(R (R Z5196 u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2072 104),Z5968,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2986 u42 42),(R Z7015 u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4783 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,(R Z5371 u86 86),Z1142,Z1142⟩,⟨Z2362,(R Z6411 u89 89),Z2362,Z2362⟩,⟨(R u127 Z3252 127),Z7445,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4934 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5636 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6696,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,Z7760,Z3439,Z3439⟩⟩,⟨⟨Z580,(R (R (R Z5066 u42 42) u84 84) u106 106),Z580,Z580⟩,⟨Z1920,Z5816,Z1920,Z1920⟩,⟨Z2776,Z6881,Z2776,Z2776⟩,Z3666⟩,⟨⟨(R u79 Z752 79),(R Z5238 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2131 u106 106),Z6043,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7077 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4855,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5398 u42 42) u86 86) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2394,(R (R Z6491 u92 92) u122 122),Z2394,Z2394⟩,⟨(R u63 Z3272 63),(R Z7589 u89 89),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z390,Z4962,Z390,Z390⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5690 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6727,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,Z7844,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z621 15),Z5139,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z1953 104),(R (R Z5839 u42 42) u106 106),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2826 63),Z6930,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3725⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2230,Z6095,Z2230,Z2230⟩,⟨Z3114,(R Z7132 u74 74),Z3114,Z3114⟩,(R (R Z4021 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4735 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z5297 u42 42) u84 84) u106 106),Z961,Z961⟩,⟨(R u100 Z2285 100),(R (R Z6165 u74 74) u122 122),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3177,(R Z7333 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z244,Z4894,Z244,Z244⟩,⟨Z1404,(R (R Z5474 u42 42) u106 106),Z1404,Z1404⟩,⟨(R Z2479 u40 40),Z6583,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,(R Z7648 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z5022 u42 42) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u100 Z1846 100),Z5740,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2701 49),Z6790,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3589⟩,⟨⟨(R Z694 u30 30),(R (R Z5173 u42 42) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2029,Z5872,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6996,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3773⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4767,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1063,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1063,Z1063⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R (R Z7411 u89 89) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z291,Z4918,Z291,Z291⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5599,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2527 113),(R Z6627 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R Z7682 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z545 79),Z5050,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1873,(R (R Z5799 u42 42) u106 106),Z1873,Z1873⟩,⟨Z2750,Z6843,Z2750,Z2750⟩,Z3637⟩,⟨⟨(R u15 Z739 15),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2080 104),Z6000,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7030 u122 122),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4791 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5384 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2369 u42 42),(R Z6436 u89 89),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3257 127),(R Z7478 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4940 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5649,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2573 113),Z6704,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R Z7765 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z587,(R Z5072 u84 84),Z587,Z587⟩,⟨Z1929,(R (R Z5820 u42 42) u106 106),Z1929,Z1929⟩,⟨Z2796,(R Z6893 u74 74),Z2796,Z2796⟩,Z3684⟩,⟨⟨(R u79 Z757 79),(R Z5244 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2189,Z6063,Z2189,Z2189⟩,⟨Z3068,(R (R Z7097 u74 74) u89 89),Z3068,Z3068⟩,Z3874⟩⟩,⟨⟨⟨Z194,Z4872,Z194,Z194⟩,⟨(R Z1259 u26 26),(R (R (R Z5402 u42 42) u86 86) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2400 u106 106),Z6539,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3292 127),(R Z7594 u89 89),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4984 u42 42) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1735 u36 36),Z5705,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6733 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z7852 u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z645 79),Z5147,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z1961 104),(R (R Z5843 u42 42) u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u127 Z2841 127),(R Z6961 u89 89),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩,⟨⟨(R u79 Z790 79),(R Z5267 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2237,(R Z6106 u74 74),Z2237,Z2237⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z7150 u74 74),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩,(R (R Z4161 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4744 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5308 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2291 u106 106),Z6234,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3199 u30 30),(R (R Z7342 u92 92) u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z255,Z4901,Z255,Z255⟩,⟨Z1414,Z5486,Z1414,Z1414⟩,⟨Z2503,Z6591,Z2503,Z2503⟩,⟨Z3328,(R Z7655 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5027,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u100 Z1853 100),Z5749,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2713 49),(R Z6813 u89 89),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3596⟩,⟨⟨(R u94 Z705 94),(R (R Z5177 u42 42) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5922,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2920 49),(R Z7000 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4773 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5351 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2347,Z6311,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R (R Z7422 u89 89) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4922 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5606,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2534 113),Z6664,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3405,(R (R Z7686 u92 92) u122 122),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z556 79),Z5054,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1893,Z5804,Z1893,Z1893⟩,⟨Z2762,Z6858,Z2762,Z2762⟩,Z3644⟩,⟨⟨(R u79 Z744 79),(R (R Z5207 u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2099,Z6019,Z2099,Z2099⟩,⟨(R u63 Z3025 63),Z7034,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3843⟩⟩,⟨⟨⟨Z141,(R Z4797 u86 86),Z141,Z141⟩,⟨(R u88 Z1161 88),(R Z5389 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2374 u42 42),(R Z6455 u92 92),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3263 127),(R (R Z7570 u89 89) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z364,(R (R (R Z4945 u42 42) u86 86) u106 106),Z364,Z364⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5661,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2595 49),(R Z6713 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,Z7792,Z3463,Z3463⟩⟩,⟨⟨Z600,(R (R Z5095 u42 42) u106 106),Z600,Z600⟩,⟨Z1933,Z5828,Z1933,Z1933⟩,⟨(R Z2804 u86 86),(R Z6899 u74 74),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3699⟩,⟨⟨(R u15 Z761 15),(R Z5249 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2203,Z6071,Z2203,Z2203⟩,⟨Z3085,(R (R Z7109 u74 74) u92 92),Z3085,Z3085⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1364,(R Z5412 u86 86),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6552,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z7611 u89 89) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4991,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1765,Z5722,Z1765,Z1765⟩,⟨Z2662,(R Z6743 u74 74),Z2662,Z2662⟩,Z3536⟩,⟨⟨(R u79 Z657 79),Z5161,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z1965 104),(R (R Z5847 u42 42) u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2860,(R Z6969 u89 89),Z2860,Z2860⟩,Z3746⟩,⟨⟨(R u79 Z794 79),(R Z5281 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2242,(R (R Z6121 u74 74) u92 92),Z2242,Z2242⟩,⟨(R u63 Z3125 63),(R (R Z7166 u74 74) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4277 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5288 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6148 u74 74),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3151 127),(R Z7295 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4886 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5439,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6563,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z7630 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z424 1),Z5004,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1788 u36 36),Z5731,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2672 u36 36),Z6769,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3559⟩,⟨⟨Z671,Z5166,Z671,Z671⟩,⟨Z1977,(R (R Z5852 u42 42) u106 106),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6976 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5318 u86 86),Z990,Z990⟩,⟨Z2321,Z6254,Z2321,Z2321⟩,⟨(R u94 Z3213 94),Z7389,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z267,Z4908,Z267,Z267⟩,⟨(R Z1471 u30 30),(R (R Z5492 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2515 49),Z6611,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z7664 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z519 15),Z5035,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1859 100),Z5791,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2732 113),(R Z6821 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3617⟩,⟨⟨(R u15 Z726 15),Z5192,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5956,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u113 Z2955 113),Z7012,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4780 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z5366 u42 42) u86 86) u106 106),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2356,(R Z6347 u122 122),Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R Z7431 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4929 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5630,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6688 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,Z7746,Z3432,Z3432⟩⟩,⟨⟨Z569,(R Z5062 u84 84),Z569,Z569⟩,⟨Z1912,Z5812,Z1912,Z1912⟩,⟨Z2773,(R Z6877 u122 122),Z2773,Z2773⟩,Z3661⟩,⟨⟨(R u79 Z749 79),(R Z5221 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2122,(R Z6032 u74 74),Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R (R Z7067 u74 74) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3860⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4836,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1217 88),(R Z5395 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2384,(R Z6476 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R (R Z7576 u89 89) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4951 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5687 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6721,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7813,Z3505,Z3505⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z5125,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1944,Z5836,Z1944,Z1944⟩,⟨(R u63 Z2814 63),Z6927,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩,⟨⟨(R u15 Z766 15),(R Z5257 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2218,Z6088,Z2218,Z2218⟩,⟨Z3094,(R (R Z7116 u74 74) u92 92),Z3094,Z3094⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4665 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,(R (R (R Z5294 u42 42) u84 84) u106 106),Z937,Z937⟩,⟨(R u100 Z2276 100),(R Z6160 u74 74),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3164 127),(R Z7322 u89 89),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4891,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1401,(R (R Z5457 u42 42) u106 106),Z1401,Z1401⟩,⟨(R Z2476 u40 40),Z6571,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3321,(R Z7644 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z450 65),Z5010,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1800 100),(R (R Z5735 u42 42) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2690 100),(R Z6781 u92 92),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3578⟩,⟨⟨Z682,Z5170,Z682,Z682⟩,⟨(R u104 Z2004 104),Z5869,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),(R Z6980 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5324 u86 86),Z1032,Z1032⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨(R Z3224 u122 122),Z7393,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z272,(R (R Z4914 u42 42) u106 106),Z272,Z272⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5506,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2524 49),Z6619,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7679 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5039 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5796 u42 42) u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2743 113),(R Z6827 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R u15 Z732 15),(R (R Z5197 u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5981 u92 92),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7027,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4786 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z5372 u86 86),Z1148,Z1148⟩,⟨Z2363,(R Z6412 u89 89),Z2363,Z2363⟩,⟨(R u127 Z3253 127),Z7450,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4935 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5637 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6699 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z7761,Z3451,Z3451⟩⟩,⟨⟨Z581,(R Z5069 u84 84),Z581,Z581⟩,⟨Z1922,(R (R Z5817 u42 42) u106 106),Z1922,Z1922⟩,⟨Z2778,(R Z6883 u122 122),Z2778,Z2778⟩,Z3668⟩,⟨⟨(R u79 Z753 79),(R Z5239 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2133 u106 106),(R Z6053 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z7079 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4857,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5399 u42 42) u86 86) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2395 u106 106),(R (R Z6492 u92 92) u122 122),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3273 63),(R Z7591 u89 89),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4980,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1712,(R (R Z5692 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6728,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,Z7846,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5141 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z1954 104),(R (R Z5840 u42 42) u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2829,(R Z6934 u92 92),Z2829,Z2829⟩,Z3726⟩,⟨⟨(R u79 Z786 79),(R Z5264 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨(R Z3118 u122 122),(R Z7135 u74 74),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5299 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u100 Z2286 100),(R (R Z6166 u74 74) u122 122),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3182,(R Z7335 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z247,Z4898,Z247,Z247⟩,⟨Z1411,Z5478,Z1411,Z1411⟩,⟨(R u104 Z2491 104),Z6584,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3325,(R Z7649 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z481 u42 42),Z5023,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5742,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2706 49),(R Z6792 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3591⟩,⟨⟨(R Z695 u30 30),(R (R Z5174 u42 42) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5882 u74 74),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6997,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4768 u84 84) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1064,(R Z5348 u86 86),Z1064,Z1064⟩,⟨Z2343,(R Z6290 u122 122),Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R Z7413 u89 89),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4919,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5600,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2528 113),Z6655,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7683 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),Z5051,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1885,(R (R Z5800 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2753,Z6844,Z2753,Z2753⟩,Z3639⟩,⟨⟨(R u15 Z741 15),(R (R Z5204 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,Z6007,Z2083,Z2083⟩,⟨Z3018,Z7031,Z3018,Z3018⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4792 u42 42) u86 86) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z5386 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2370 u42 42),(R Z6440 u89 89),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3258 127),Z7480,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4941 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1629 u30 30),Z5650,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6707 u122 122),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3458,Z7766,Z3458,Z3458⟩⟩,⟨⟨Z588,(R Z5079 u86 86),Z588,Z588⟩,⟨Z1930,(R (R Z5821 u42 42) u106 106),Z1930,Z1930⟩,⟨(R Z2801 u86 86),(R Z6896 u74 74),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3686⟩,⟨⟨Z758,(R Z5245 u84 84),Z758,Z758⟩,⟨Z2191,Z6064,Z2191,Z2191⟩,⟨Z3071,(R (R Z7102 u74 74) u89 89),Z3071,Z3071⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1260 u26 26),(R Z5404 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2401,Z6540,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R Z7595 u89 89),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4987,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5717,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2647,(R (R Z6735 u74 74) u89 89),Z2647,Z2647⟩,Z3528⟩,⟨⟨(R u79 Z646 79),Z5157,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1962 104),(R (R Z5844 u42 42) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z2847 127),(R Z6966 u89 89),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3741⟩,⟨⟨(R u79 Z791 79),(R Z5277 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2238,(R Z6108 u74 74),Z2238,Z2238⟩,⟨(R Z3122 u92 92),(R (R Z7151 u74 74) u122 122),(R Z3122 u92 92),(R Z3122 u92 92)⟩,(R (R Z4163 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),(R Z5309 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2295,(R Z6242 u89 89),Z2295,Z2295⟩,⟨(R Z3200 u30 30),Z7357,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z259,Z4902,Z259,Z259⟩,⟨(R Z1416 u26 26),(R (R Z5488 u42 42) u106 106),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2509 49),Z6592,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R Z7656 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5028,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5750,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2717 49),(R Z6815 u89 89),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3613⟩,⟨⟨(R u94 Z707 94),Z5188,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5930,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2921 49),Z7006,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4775 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5354 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2348,Z6315,Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R Z7424 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4924 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5607,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2537 113),Z6667,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R (R Z7687 u92 92) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z557 79),Z5055,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1894,Z5805,Z1894,Z1894⟩,⟨Z2764,Z6860,Z2764,Z2764⟩,Z3645⟩,⟨⟨(R u79 Z745 79),(R Z5213 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2102,Z6020,Z2102,Z2102⟩,⟨(R u63 Z3036 63),(R Z7035 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3847⟩⟩,⟨⟨⟨Z149,(R Z4798 u86 86),Z149,Z149⟩,⟨(R u88 Z1162 88),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2376,(R Z6456 u92 92),Z2376,Z2376⟩,⟨(R u63 Z3265 63),(R (R Z7572 u89 89) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4946 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5673 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6715,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,Z7808,Z3464,Z3464⟩⟩,⟨⟨Z609,Z5101,Z609,Z609⟩,⟨Z1934,Z5832,Z1934,Z1934⟩,⟨(R Z2805 u86 86),(R (R Z6900 u74 74) u122 122),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3703⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2204,Z6072,Z2204,Z2204⟩,⟨Z3086,(R (R Z7110 u74 74) u92 92),Z3086,Z3086⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4882,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1366,(R Z5413 u86 86),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6555,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7622 u89 89) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4993,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1782,Z5723,Z1782,Z1782⟩,⟨Z2665,(R Z6746 u74 74),Z2665,Z2665⟩,Z3538⟩,⟨⟨(R u79 Z658 79),Z5162,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1966 104),(R (R Z5848 u42 42) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2870,(R (R Z6970 u89 89) u122 122),Z2870,Z2870⟩,Z3756⟩,⟨⟨Z810,(R Z5282 u84 84),Z810,Z810⟩,⟨Z2248,(R (R Z6124 u74 74) u92 92),Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R (R Z7169 u74 74) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4279 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4651 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5291 u84 84),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6152 u74 74),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),Z7302,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4887 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1392 u92 92),(R (R Z5447 u42 42) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,Z6564,Z2454,Z2454⟩,⟨Z3318,(R (R Z7631 u89 89) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5005 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1789 u36 36),(R (R Z5732 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2673 u36 36),Z6774,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3560⟩,⟨⟨Z676,Z5167,Z676,Z676⟩,⟨Z1990,Z5853,Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6977 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5319 u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2326,Z6256,Z2326,Z2326⟩,⟨(R u94 Z3218 94),Z7390,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z268,Z4910,Z268,Z268⟩,⟨(R u94 Z1481 94),(R (R Z5493 u42 42) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2518 49),Z6612,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z7665 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5036 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u100 Z1860 100),Z5792,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2733 113),(R Z6824 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩,⟨⟨(R u15 Z728 15),(R (R Z5193 u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2070 104),(R Z5960 u74 74),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2966,Z7013,Z2966,Z2966⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4781 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R Z5369 u86 86),Z1129,Z1129⟩,⟨Z2357,(R (R Z6404 u89 89) u92 92),Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z7432 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4930 u42 42) u84 84) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5634 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),Z6691,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z7747 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z576,(R Z5064 u84 84),Z576,Z576⟩,⟨Z1918,Z5813,Z1918,Z1918⟩,⟨Z2774,Z6878,Z2774,Z2774⟩,Z3663⟩,⟨⟨(R u79 Z750 79),(R Z5235 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2125,Z6038,Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R (R Z7070 u74 74) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3861⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4842 u42 42) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1228 88),(R Z5396 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2388,(R Z6480 u92 92),Z2388,Z2388⟩,⟨(R u63 Z3270 63),(R (R (R Z7577 u89 89) u92 92) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4957,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5688 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6723,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,Z7815,Z3506,Z3506⟩⟩,⟨⟨(R Z616 u92 92),Z5129,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u104 Z1951 104),Z5837,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2815 63),Z6928,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3722⟩,⟨⟨(R u15 Z767 15),(R Z5259 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2219,Z6091,Z2219,Z2219⟩,⟨Z3096,(R (R (R Z7117 u74 74) u92 92) u122 122),Z3096,Z3096⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R (R Z5295 u42 42) u84 84) u106 106),Z940,Z940⟩,⟨(R u100 Z2277 100),(R Z6163 u74 74),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3166 127),(R Z7327 u89 89),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4892,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1402,Z5462,Z1402,Z1402⟩,⟨Z2477,Z6579,Z2477,Z2477⟩,⟨Z3322,(R Z7646 u92 92),Z3322,Z3322⟩⟩,⟨⟨Z460,Z5011,Z460,Z460⟩,⟨Z1817,(R (R Z5736 u42 42) u106 106),Z1817,Z1817⟩,⟨(R Z2695 u84 84),Z6785,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3579⟩,⟨⟨Z686,Z5171,Z686,Z686⟩,⟨(R u104 Z2006 104),Z5870,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),(R (R Z6981 u92 92) u122 122),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5341 u86 86),Z1046,Z1046⟩,⟨Z2338,Z6276,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z7395,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z282,Z4916,Z282,Z282⟩,⟨(R u94 Z1530 94),Z5507,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2525 113),Z6620,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7680 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5040 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u100 Z1868 100),(R (R Z5797 u42 42) u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2744 113),(R (R Z6828 u92 92) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩,⟨⟨(R u15 Z735 15),(R (R Z5199 u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5991,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7028,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4788 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1151 u24 24),(R Z5382 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2364,(R Z6416 u89 89),Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z7452 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4936 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1606,Z5647,Z1606,Z1606⟩,⟨(R u113 Z2568 113),(R Z6700 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,Z7763,Z3452,Z3452⟩⟩,⟨⟨Z584,(R Z5070 u84 84),Z584,Z584⟩,⟨Z1923,(R (R Z5818 u42 42) u106 106),Z1923,Z1923⟩,⟨Z2787,(R (R Z6889 u74 74) u92 92),Z2787,Z2787⟩,Z3680⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2134 u106 106),(R Z6055 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z7081 u74 74) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4869 u42 42) u106 106),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2396 u106 106),Z6535,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3274 63),(R Z7592 u89 89),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4982,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5703,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2634 113),Z6729,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R Z7848 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z630 15),Z5144,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1955,(R (R Z5841 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u127 Z2837 127),Z6943,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩,⟨⟨(R u79 Z788 79),(R Z5265 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2235,(R Z6099 u122 122),Z2235,Z2235⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7136 u74 74) u122 122),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩,(R Z4059 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4740,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5302 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2287,(R (R Z6167 u74 74) u122 122),Z2287,Z2287⟩,⟨Z3188,(R Z7338 u92 92),Z3188,Z3188⟩⟩,⟨⟨Z249,Z4899,Z249,Z249⟩,⟨Z1412,Z5479,Z1412,Z1412⟩,⟨(R u104 Z2495 104),Z6587,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3326,(R Z7650 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5025,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5747,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2707 49),(R (R Z6806 u89 89) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3593⟩,⟨⟨(R Z696 u30 30),(R (R Z5175 u42 42) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2058 104),Z5890,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2912,Z6998,Z2912,Z2912⟩,Z3793⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4771 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5349 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2344,(R Z6292 u122 122),Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z7415 u89 89),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4920,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5601 u42 42) u106 106),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2530 113),Z6656,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7684 u92 92) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),Z5052,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1886,(R (R Z5801 u42 42) u106 106),Z1886,Z1886⟩,⟨Z2755,Z6845,Z2755,Z2755⟩,Z3641⟩,⟨⟨(R u79 Z742 79),(R (R Z5205 u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2095,Z6012,Z2095,Z2095⟩,⟨(R u63 Z3019 63),Z7032,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4793 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R Z5387 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2371 u42 42),(R (R Z6446 u89 89) u122 122),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3259 127),(R Z7487 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z353,(R Z4943 u86 86),Z353,Z353⟩,⟨(R (R Z1630 u24 24) u30 30),Z5652,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6708 u122 122),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3460,(R Z7767 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z590,(R (R (R Z5081 u42 42) u86 86) u106 106),Z590,Z590⟩,⟨Z1931,(R (R Z5822 u42 42) u106 106),Z1931,Z1931⟩,⟨(R Z2802 u86 86),(R Z6897 u74 74),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3688⟩,⟨⟨(R u15 Z759 15),(R Z5246 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2197,Z6067,Z2197,Z2197⟩,⟨Z3073,(R (R (R Z7106 u74 74) u89 89) u122 122),Z3073,Z3073⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R Z5406 u86 86),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6547,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7596 u89 89) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4989,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1737 u42 42),(R (R Z5718 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2654,(R (R Z6736 u74 74) u92 92),Z2654,Z2654⟩,Z3531⟩,⟨⟨(R u79 Z648 79),(R (R Z5158 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1963 104),(R (R Z5845 u42 42) u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z2852 127),(R Z6967 u89 89),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3742⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2240,(R Z6112 u74 74),Z2240,Z2240⟩,⟨(R (R Z3123 u92 92) u122 122),(R (R Z7162 u74 74) u122 122),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩,(R (R Z4189 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4747,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z978,(R Z5310 u84 84),Z978,Z978⟩,⟨Z2300,(R Z6244 u89 89),Z2300,Z2300⟩,⟨(R Z3201 u30 30),Z7358,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z261,Z4903,Z261,Z261⟩,⟨(R Z1420 u26 26),(R (R Z5489 u42 42) u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2510 49),Z6595,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z7658 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5029 u42 42) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5751,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2719 49),(R Z6816 u89 89),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3614⟩,⟨⟨(R u94 Z711 94),Z5189,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5934,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2930 49),Z7007,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4776 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1086,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1086,Z1086⟩,⟨Z2350,Z6331,Z2350,Z2350⟩,⟨(R u63 Z3245 63),(R Z7426 u92 92),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z300,(R Z4925 u84 84),Z300,Z300⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5618 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6675,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3417,Z7743,Z3417,Z3417⟩⟩,⟨⟨Z562,Z5056,Z562,Z562⟩,⟨Z1896,Z5806,Z1896,Z1896⟩,⟨Z2767,Z6861,Z2767,Z2767⟩,Z3647⟩,⟨⟨(R u79 Z746 79),(R Z5214 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2104 u42 42),Z6023,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),(R Z7036 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3848⟩⟩,⟨⟨⟨Z153,(R (R Z4806 u42 42) u106 106),Z153,Z153⟩,⟨Z1167,(R Z5392 u86 86),Z1167,Z1167⟩,⟨Z2377,(R Z6460 u92 92),Z2377,Z2377⟩,⟨(R u63 Z3266 63),(R (R Z7573 u89 89) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4948 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5677,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6716,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,Z7809,Z3465,Z3465⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z5116,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨Z1941,Z5833,Z1941,Z1941⟩,⟨Z2806,(R Z6920 u92 92),Z2806,Z2806⟩,Z3704⟩,⟨⟨(R u15 Z763 15),(R Z5254 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2210,Z6083,Z2210,Z2210⟩,⟨Z3087,(R (R Z7113 u74 74) u92 92),Z3087,Z3087⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4883 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1387,(R Z5414 u86 86),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6556,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7625 u89 89),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4995 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1783,Z5724,Z1783,Z1783⟩,⟨(R Z2668 u36 36),(R (R Z6747 u74 74) u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3539⟩,⟨⟨(R u79 Z659 79),Z5163,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1967,(R (R Z5849 u42 42) u106 106),Z1967,Z1967⟩,⟨(R Z2880 u40 40),(R Z6972 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5283 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2249,(R Z6132 u74 74),Z2249,Z2249⟩,⟨(R u63 Z3128 63),(R Z7170 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4285 u42 42) u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4661 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R (R Z5292 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨(R u100 Z2273 100),(R Z6155 u74 74),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3153 127),Z7304,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4888 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1399,Z5451,Z1399,Z1399⟩,⟨Z2470,(R Z6567 u122 122),Z2470,Z2470⟩,⟨Z3319,(R (R Z7632 u89 89) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z429,Z5008,Z429,Z429⟩,⟨(R u100 Z1796 100),(R (R Z5733 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),Z6775,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3561⟩,⟨⟨Z678,Z5168,Z678,Z678⟩,⟨(R Z2001 u40 40),Z5859,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6978 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1023,Z1023⟩,⟨Z2327,Z6260,Z2327,Z2327⟩,⟨(R u94 Z3219 94),(R Z7391 u122 122),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z269,Z4912,Z269,Z269⟩,⟨(R u94 Z1482 94),Z5503,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2520 49),Z6615,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3375,(R Z7673 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5037 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5793,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2738 113),(R Z6825 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩,⟨⟨(R u15 Z730 15),(R (R Z5195 u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2071 104),Z5966,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2976,Z7014,Z2976,Z2976⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4782 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R Z5370 u86 86),Z1141,Z1141⟩,⟨Z2358,(R Z6409 u89 89),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z7433 u92 92) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4933 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5635 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6692,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7759,Z3437,Z3437⟩⟩,⟨⟨Z579,(R Z5065 u84 84),Z579,Z579⟩,⟨Z1919,Z5814,Z1919,Z1919⟩,⟨Z2775,Z6879,Z2775,Z2775⟩,Z3665⟩,⟨⟨(R u79 Z751 79),(R Z5236 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u106 106),Z6040,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7074 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3863⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4850,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2390,(R Z6485 u92 92),Z2390,Z2390⟩,⟨(R u63 Z3271 63),(R Z7588 u89 89),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4959 u42 42) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5689 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6726,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3510,(R Z7817 u122 122),Z3510,Z3510⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R (R Z5131 u42 42) u106 106),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨(R u104 Z1952 104),(R (R Z5838 u42 42) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z2824 63),Z6929,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3724⟩,⟨⟨(R u15 Z768 15),(R Z5260 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2225,Z6092,Z2225,Z2225⟩,⟨Z3105,(R Z7129 u74 74),Z3105,Z3105⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4734 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R (R Z5296 u42 42) u84 84) u106 106),Z941,Z941⟩,⟨Z2278,(R Z6164 u74 74),Z2278,Z2278⟩,⟨Z3175,(R (R Z7331 u89 89) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z239 65),Z4893,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,Z5473,Z1403,Z1403⟩,⟨(R Z2478 u40 40),Z6580,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3323,(R Z7647 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z470,Z5021,Z470,Z470⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5737 u42 42) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2700,Z6788,Z2700,Z2700⟩,Z3587⟩,⟨⟨Z689,(R (R Z5172 u42 42) u106 106),Z689,Z689⟩,⟨(R u104 Z2007 104),Z5871,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6993,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3769⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4766,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1048,(R Z5343 u86 86),Z1048,Z1048⟩,⟨Z2340,Z6280,Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R Z7397 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z288,Z4917,Z288,Z288⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5594,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2526 113),Z6624,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R (R Z7681 u92 92) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5041 u42 42) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1871,(R (R Z5798 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z6840,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩,⟨⟨(R u15 Z738 15),(R (R Z5200 u84 84) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5996,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7029,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4790 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5383 u42 42) u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2368,(R Z6432 u89 89),Z2368,Z2368⟩,⟨(R u127 Z3255 127),(R Z7467 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4939 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5648,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6703,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3455,Z7764,Z3455,Z3455⟩⟩,⟨⟨Z585,(R Z5071 u84 84),Z585,Z585⟩,⟨Z1924,(R (R Z5819 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2793,(R Z6891 u74 74),Z2793,Z2793⟩,Z3683⟩,⟨⟨(R u79 Z755 79),(R Z5243 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2135,(R Z6056 u92 92),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R (R Z7095 u74 74) u89 89) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3873⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4870,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2397 u106 106),Z6536,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3291 127),(R Z7593 u89 89),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4983,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5704,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2635 113),(R Z6730 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7849,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z634 15),Z5146,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1960,(R (R Z5842 u42 42) u106 106),Z1960,Z1960⟩,⟨(R u127 Z2840 127),(R (R Z6959 u89 89) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3737⟩,⟨⟨(R u79 Z789 79),(R Z5266 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2236,(R Z6100 u122 122),Z2236,Z2236⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z7144 u74 74) u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,(R (R Z4093 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5307 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u100 Z2288 100),(R (R Z6168 u74 74) u122 122),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3194,(R Z7341 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z251,Z4900,Z251,Z251⟩,⟨Z1413,(R (R Z5481 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u104 Z2497 104),Z6588,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3327,(R (R Z7651 u92 92) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5026,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5748,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2712 49),(R Z6808 u89 89),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3595⟩,⟨⟨(R Z697 u30 30),(R (R Z5176 u42 42) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z2059 104),Z5918,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u49 Z2917 49),Z6999,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R Z4772 u84 84),Z88,Z88⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5350 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2345,(R Z6301 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z7420 u89 89),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4921 u84 84) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1542 94),Z5604,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2531 113),Z6663,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R Z7685 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),Z5053,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1892,Z5803,Z1892,Z1892⟩,⟨Z2757,Z6846,Z2757,Z2757⟩,Z3642⟩,⟨⟨(R u79 Z743 79),(R (R Z5206 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2096,Z6015,Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R Z7033 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3842⟩⟩,⟨⟨⟨Z139,(R Z4795 u86 86),Z139,Z139⟩,⟨(R u88 Z1159 88),(R Z5388 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2373 u42 42),(R (R Z6448 u89 89) u122 122),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3260 127),(R (R Z7568 u89 89) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z354,(R Z4944 u86 86),Z354,Z354⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5654,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2594,(R Z6711 u122 122),Z2594,Z2594⟩,⟨Z3462,(R Z7768 u122 122),Z3462,Z3462⟩⟩,⟨⟨Z591,(R Z5086 u86 86),Z591,Z591⟩,⟨Z1932,Z5824,Z1932,Z1932⟩,⟨(R Z2803 u86 86),(R Z6898 u74 74),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3697⟩,⟨⟨(R u15 Z760 15),(R Z5247 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨Z3082,(R (R Z7108 u74 74) u92 92),Z3082,Z3082⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R Z5408 u86 86),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6551,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7604 u89 89) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z406,Z4990,Z406,Z406⟩,⟨(R Z1763 u106 106),Z5719,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2656,(R Z6738 u74 74),Z2656,Z2656⟩,Z3534⟩,⟨⟨(R u79 Z656 79),Z5159,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1964 104),(R (R Z5846 u42 42) u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2859,(R Z6968 u89 89),Z2859,Z2859⟩,Z3745⟩,⟨⟨(R u79 Z793 79),(R Z5280 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2241,(R (R Z6120 u74 74) u89 89),Z2241,Z2241⟩,⟨Z3124,(R Z7165 u74 74),Z3124,Z3124⟩,(R (R Z4191 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4749,Z35,Z35⟩,⟨Z979,(R Z5311 u84 84),Z979,Z979⟩,⟨Z2303,(R Z6246 u92 92),Z2303,Z2303⟩,⟨(R Z3203 u30 30),Z7359,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z262,(R Z4904 u84 84),Z262,Z262⟩,⟨Z1447,(R (R Z5490 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z6599 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3353,(R Z7662 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z517 15),Z5032,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5752,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2727 113),(R (R Z6817 u89 89) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3615⟩,⟨⟨(R u94 Z717 94),Z5190,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5942,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u49 Z2932 49),(R Z7008 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R Z5364 u86 86),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2351,Z6336,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7429 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4926 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5623,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6680,Z2541,Z2541⟩,⟨Z3418,Z7744,Z3418,Z3418⟩⟩,⟨⟨Z565,(R (R Z5057 u84 84) u86 86),Z565,Z565⟩,⟨Z1897,Z5807,Z1897,Z1897⟩,⟨Z2768,Z6875,Z2768,Z2768⟩,Z3649⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2107 u42 42),(R Z6027 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R (R Z7056 u74 74) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3854⟩⟩,⟨⟨⟨Z158,Z4827,Z158,Z158⟩,⟨Z1181,(R Z5393 u86 86),Z1181,Z1181⟩,⟨Z2378,(R Z6472 u92 92),Z2378,Z2378⟩,⟨(R u63 Z3267 63),(R (R Z7574 u89 89) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4949 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5680 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6718 u89 89),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,Z7810,Z3467,Z3467⟩⟩,⟨⟨(R Z613 u74 74),Z5118,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1942,Z5834,Z1942,Z1942⟩,⟨(R u63 Z2808 63),Z6922,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3706⟩,⟨⟨(R u15 Z764 15),(R Z5255 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2212,Z6084,Z2212,Z2212⟩,⟨Z3091,(R (R Z7114 u74 74) u92 92),Z3091,Z3091⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4884 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5415 u86 86),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6559,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7626 u89 89) u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4998,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1786 u36 36),(R (R Z5725 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2670 u36 36),Z6764,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3542⟩,⟨⟨(R u79 Z660 79),Z5164,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1970,(R (R Z5850 u42 42) u106 106),Z1970,Z1970⟩,⟨(R Z2881 u24 24),(R Z6973 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5284 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2252,(R Z6136 u74 74),Z2252,Z2252⟩,⟨(R u63 Z3136 63),(R (R Z7171 u74 74) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R (R Z4287 u42 42) u86 86) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25051 ok25051)
