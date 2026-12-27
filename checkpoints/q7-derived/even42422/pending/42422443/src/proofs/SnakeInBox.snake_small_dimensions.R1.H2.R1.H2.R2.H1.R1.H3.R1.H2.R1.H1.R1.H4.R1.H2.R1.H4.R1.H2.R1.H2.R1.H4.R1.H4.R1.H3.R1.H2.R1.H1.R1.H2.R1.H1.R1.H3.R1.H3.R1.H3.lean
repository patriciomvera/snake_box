import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s25101 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1564815) (lf 983080) (lf 1564815) (lf 1564815)) (node (lf 13893165191) (lf 103360468844592) (lf 13893165191) (lf 13893165191)) (node (lf 2105581) (lf 1098968476816900132) (lf 2105581) (lf 2105581))) (node (node (lf 9740061028098481635332) (lf 1335416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400875) (lf 14630469708) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1062972121565462608) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926889558077) (lf 882803388063301680) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013723795) (lf 983056) (lf 12013723795) (lf 12013723795)) (node (lf 16443220153) (lf 954876376337989708) (lf 16443220153) (lf 16443220153)) (node (lf 51133398278219) (lf 103363220307976) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 8707773031077955321912) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 927825094175735832) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 882810539720867852) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 111060070252556) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440961))) (node (node (node (lf 1204363) (lf 878287699444989976) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 1135012667535654952) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 12819251250) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880243) (lf 8707773020082839044132) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 117660831105100) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 138553498501216) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211795902611) (lf 1099008064269221996) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664527069) (lf 909830483788398640) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312403) (lf 963886874261880848) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 1135026961187029068) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 129751499767816) (lf 53332555817045) (lf 53332555817045)) (node (lf 3424537) (lf 108864805060676) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 113260167282716) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472861) (lf 105013292957716) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 8707601874500905631764) (lf 1925283) (lf 1925283)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 864780749122306076) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069458231330) (lf 102266258800686) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59928551710789) (lf 12617244732) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 990883183661023270) (lf 8121147479) (lf 8121147479))) (node (node (lf 9463480452) (lf 1008926176385433690) (lf 9463480452) (lf 9463480452)) (node (lf 8781505959233624260750) (lf 100063611813942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 81372987424776) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105583) (lf 936859778536783920) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 83567984312344) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 9298167932724164952142) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 8707601870102859120652) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326245) (lf 114362765934666) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682645) (lf 927827290380402716) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 1004411579561197604) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 101165002326036) (lf 7315742763) (lf 7315742763)) (lf 3440987))) (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 12482871354) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 13289119814) (lf 1695823) (lf 1695823)) (node (lf 8389615707) (lf 828755793683021866) (lf 8389615707) (lf 8389615707))) (node (node (lf 44533509398541) (lf 5100601360) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308986035) (lf 981890277923455040) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 7231889363602151653384) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658067521) (lf 1062970465587003440) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428900450345598996) (lf 819738703118647320) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 1564767) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 7231925394598193938444) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3227955) (lf 129757136912476) (lf 3227955) (lf 3227955))) (node (node (lf 221199) (lf 954848890963263516) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1062940778773078054) (lf 1663171) (lf 1663171)) (node (lf 1639370194860933196) (lf 7674593222366639472676) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3309933)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 2214830105) (lf 864791188308672552) (lf 2214830105) (lf 2214830105)) (node (lf 1630405) (lf 115461539381296) (lf 1630405) (lf 1630405)) (node (lf 1990771) (lf 7231970443788607258660) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 107214061273134) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 116562057658446) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206735) (lf 1062972121699680338) (lf 15101206735) (lf 15101206735)) (node (lf 68726792364093) (lf 990889780730806320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 1008911876090232848) (lf 14161436819) (lf 14161436819)) (node (lf 12684927125) (lf 113257751363660) (lf 12684927125) (lf 12684927125)) (node (lf 121510733439179) (lf 7674728314962298044424) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 129754720993336) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 8265105198911463276568) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 945860934504169484) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 114358605185036) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3547567))) (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (node (lf 1008911880453062808) (lf 123151745384488) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 120410416439435) (lf 882810542673657912) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224480056519836713138) (lf 120957285662756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 138549404860492) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 9297996778346138517550) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 630578717843881992) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445872513900345131196) (lf 990895278289027120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117108525703317) (lf 1008923970718318608) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 7896161339924160348238) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294605) (lf 666609713886167052) (lf 51133398294605) (lf 51133398294605)) (node (lf 3440925) (lf 8707773037675025088580) (lf 3440925) (lf 3440925))) (node (node (lf 51131384569877) (lf 123155772080156) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 909832138022010900) (lf 532543) (lf 532543)) (node (lf 133056612024482) (lf 765693303735009300) (lf 133056612024482) (lf 133056612024482)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 107212853674012) (lf 10000375941) (lf 10000375941)) (node (lf 11074289796) (lf 123156980039726) (lf 11074289796) (lf 11074289796)) (node (lf 59928551710733) (lf 909834883244310596) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880279) (lf 101166210285606) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 83565568262160) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 954863184614424630) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 90169080578056) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056431) (lf 1098989367538040880) (lf 2056431) (lf 2056431))) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 963886876543598676) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890978005) (lf 765688905688498188) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424553) (lf 129755928952906) (lf 3424553) (lf 3424553))) (node (node (lf 121506572181645) (lf 1008892084881031196) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118368) (lf 14966620196) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040960235) (lf 7453367392674450538516) (lf 16040960235) (lf 16040960235)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (node (lf 100066766635142) (lf 138550948364346) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912858300615) (lf 945866978798223434) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980599027) (lf 945849385739485226) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429036952849072140) (lf 8053391376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685090995) (lf 7822347334334842257472) (lf 12685090995) (lf 12685090995)) (node (lf 1098999269653250196) (lf 801715503818473480) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105597) (lf 103366038880306) (lf 2105597) (lf 2105597))) (node (node (lf 101715094462613) (lf 8265006119719660945432) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624059232299) (lf 909801897895477256) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826911) (lf 101164465455116) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 1319067) (lf 8265123215508996046876) (lf 1319067) (lf 1319067)) (node (lf 11953868503918561476612) (lf 860288695306485802) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16980484331) (lf 7453250307880231714852) (lf 16980484331) (lf 16980484331)) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 1597475) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 864793387331960872) (lf 2214797329) (lf 2214797329)) (node (lf 1712325) (lf 1826864) (lf 1712325) (lf 1712325)) (node (lf 7986896947) (lf 7453367401470543560740) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033271307) (lf 864793393975787578) (lf 5033271307) (lf 5033271307)) (node (lf 129204361715851) (lf 123159530176596) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 14967079004) (lf 1728595) (lf 1728595)) (node (lf 139105067180253) (lf 891813885987192880) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182728842672787832836) (lf 123151745384464) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846777896962130068) (lf 1008922871206674508) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 138003407855819) (lf 7674755336560062316552) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326221) (lf 9002893916859104002108) (lf 3326221) (lf 3326221))) (node (node (lf 12550627475) (lf 85767007567900) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 14966423564) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 120955675049996) (lf 876645) (lf 876645)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 107212584878104) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 1008922871206674472) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 14966784056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724918087124272316500) (lf 765703199339659302) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944059559941) (lf 1008919577168183374) (lf 15944059559941) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 8265123225404600696878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 7674476113383164837896) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1056887) (lf 909834881834975280) (lf 1056887) (lf 1056887))) (node (node (lf 10537312389) (lf 6862891440528599253016) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398229021) (lf 81373255860236) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440927) (lf 8707800059272789360708) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 6863008536317934354460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 9932890132) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 882786895388868628) (lf 7852564549) (lf 7852564549)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 548904) (lf 13221666949) (lf 13221666949)) (node (lf 30239321546759) (lf 105565330604086) (lf 30239321546759) (lf 30239321546759)) (node (lf 59929625501773) (lf 13154115652) (lf 59929625501773) (lf 59929625501773)) (node (lf 66528440393785) (lf 107763280150566) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222795) (lf 1008889885857349648) (lf 11745222795) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 8265006138411358617658) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510330785941) (lf 6567788562548890320904) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023647) (lf 1098992666072973360) (lf 2023647) (lf 2023647))) (node (node (lf 12282159239) (lf 113259898847256) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 8265123247394833252438) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 846753699786522636) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260715) (lf 120960238452816) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615939732) (lf 7896134290838605381660) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 1004396186532397094) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 8707773011286746021908) (lf 16040943819) (lf 16040943819)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061863) (lf 117660629778496) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717199) (lf 14966931530) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315739) (lf 6936777505910978658346) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 12482723856) (lf 5570207763) (lf 5570207763)) (node (lf 12685041829) (lf 927847084408291392) (lf 12685041829) (lf 12685041829)) (node (lf 135804116164807) (lf 936823494652854280) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105537) (lf 120958225186866) (lf 2105537) (lf 2105537))) (node (node (lf 101715631349897) (lf 954846689524023320) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550600218) (lf 860268902083624972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 8707709956493916209164) (lf 778319) (lf 778319)) (lf 3440955)) (node (node (lf 1826977) (lf 12482723880) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 1004418177033715754) (lf 14295801989) (lf 14295801989)) (node (lf 1958123) (lf 882795691481890852) (lf 1958123) (lf 1958123)) (lf 3342709)))) (node (node (node (node (lf 1138823) (lf 1335312) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 105558217064488) (lf 6509830161) (lf 6509830161)) (node (lf 114362498449544) (lf 1004406082942500914) (lf 114362498449544) (lf 114362498449544)) (node (lf 16846332147) (lf 9002893903664964468772) (lf 16846332147) (lf 16846332147))) (node (node (lf 9597722763) (lf 105564055994432) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 123159664394326) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 16376127604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141304224719069) (lf 990893079265738800) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046451145187332) (lf 981897974504865808) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1098981675118133396) (lf 1008923970718318668) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956933029675162) (lf 8117504215927661133832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 9002947960054632546364) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 100066027552796) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 1098983321835044876) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 9003074034455920082956) (lf 942187) (lf 942187)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 1008923970718318632) (lf 1400995) (lf 1400995)) (node (lf 51132727140427) (lf 882810542942093372) (lf 51132727140427) (lf 51132727140427)) (node (lf 16443662549) (lf 846767993437683750) (lf 16443662549) (lf 16443662549))) (node (node (lf 9887797112474035109892) (lf 1008922875703066708) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 7822284278442500816950) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 6051198663690790535176) (lf 64327672045651) (lf 64327672045651)) (node (lf 974943) (lf 1062957271447273520) (lf 974943) (lf 974943))) (node (node (lf 1237015) (lf 9297861658262689251352) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8265123242996786741326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 7231862344203410636812) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195173) (lf 129755526299716) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 8264979100320919928860) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1004396186398179364) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1098959680723877908) (lf 7986798631) (lf 7986798631)) (lf 3490135))) (node (node (node (lf 1006706695) (lf 13087653934) (lf 1006706695) (lf 1006706695)) (node (lf 56628003266567) (lf 123157516910646) (lf 56628003266567) (lf 56628003266567)) (node (lf 51132458639373) (lf 1062957271447494724) (lf 51132458639373) (lf 51132458639373)) (node (lf 1693419988264583224) (lf 114360350015526) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 13892968591) (lf 327696) (lf 13892968591) (lf 13892968591)) (node (lf 12550856883) (lf 8265105217603160948794) (lf 12550856883) (lf 12550856883)) (node (lf 134705007206597) (lf 91268592222216) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445859000902036996286) (lf 1098993765584617520) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31337759301653) (lf 10201530392) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 1008926171352268890) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218653) (lf 9395634188) (lf 139103322218653) (lf 139103322218653)) (node (lf 3506479) (lf 9003074071839315427408) (lf 3506479) (lf 3506479))) (node (node (lf 270363) (lf 9298086840443081441308) (lf 270363) (lf 270363)) (node (lf 614467) (lf 1004418176765280294) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 134150351650836) (lf 15772246187) (lf 15772246187)) (lf 3162467))) (node (node (node (lf 22541666230281) (lf 14362632278) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 138551351017536) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 1099000918181838922) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846119099) (lf 120957688315946) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 14227767312) (lf 10134659219) (lf 10134659219)) (node (lf 16443138213) (lf 9298113881832055013440) (lf 16443138213) (lf 16443138213)) (node (lf 1108007568553951382) (lf 7231925392399170682888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 7674728341350577111096) (lf 3219847) (lf 3219847))) (node (node (lf 828746454143238280) (lf 1134990677303197720) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 1004400582834143244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 8117450174931155845132) (lf 1827023) (lf 1827023)) (lf 3277117)) (node (node (lf 1826971) (lf 14227767336) (lf 1826971) (lf 1826971)) (node (lf 56630687883271) (lf 1062954526829281322) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943791) (lf 945846087204601892) (lf 16040943791) (lf 16040943791)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 16912449576) (lf 1826959) (lf 1826959)) (node (lf 14430036103) (lf 107764957872176) (lf 14430036103) (lf 14430036103)) (node (lf 1941713) (lf 8707664933691781955620) (lf 1941713) (lf 1941713))) (node (node (lf 10268778631) (lf 1597560) (lf 10268778631) (lf 10268778631)) (node (lf 32438747488267) (lf 15033172044) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523155985) (lf 14094426194) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329366109) (lf 936846584397054000) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 16912449552) (lf 14161207443) (lf 14161207443)) (node (lf 12416491669) (lf 963883575726948428) (lf 12416491669) (lf 12416491669)) (node (lf 67626072694859) (lf 8117414143935113560072) (lf 67626072694859) (lf 67626072694859)) (node (lf 3318163) (lf 114361557975096) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 9298086838244058185752) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 882782499154460684) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 8117477196528920117260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3473729))) (node (node (node (lf 1335435) (lf 10200834072) (lf 1335435) (lf 1335435)) (node (lf 12953329817) (lf 113254932774952) (lf 12953329817) (lf 12953329817)) (node (lf 99740291233316286277107722) (lf 14966734898) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315731) (lf 114360215797796) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 123156241842252) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 16912449656) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605361361107) (lf 1099008066416705644) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664395965) (lf 936852081955274800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14295408787) (lf 1008922871206674448) (lf 14295408787) (lf 14295408787)) (node (lf 65424633258023) (lf 123153356161100) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 134149546344456) (lf 53332555817037) (lf 53332555817037)) (node (lf 3490073) (lf 7674755369545411149892) (lf 3490073) (lf 3490073))) (node (node (lf 33537319477261) (lf 116558702215196) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091037) (lf 860288693830090772) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 747678905225494548) (lf 1990851) (lf 1990851)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 927831143905607708) (lf 10000343173) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 105564793733166) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 14966816828) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1098969576328527910) (lf 8121147447) (lf 8121147447))) (node (node (lf 10470137994) (lf 1135026963804553306) (lf 10470137994) (lf 10470137994)) (node (lf 35737416622121) (lf 7896134305132256542774) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 8117233999950018412552) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105567) (lf 13556596784) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 954846689523728408) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 1135020364117508174) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995575837) (lf 747674507178983436) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162407) (lf 8117504252211544850506) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682637) (lf 954848888547278876) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288176160) (lf 1004413778584485924) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449960491) (lf 7674692292762348781588) (lf 7449960491) (lf 7449960491)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 13087752250) (lf 4765048839) (lf 4765048839)) (node (lf 819750800901554310) (lf 116560715481146) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523139655) (lf 13288333382) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389615675) (lf 846770192460939306) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398537) (lf 113254932480016) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213631667) (lf 1008911876090331200) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653364884) (lf 7453250292487068925960) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8658034785) (lf 1098999263142838320) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598984) (lf 7084387477402337886232) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 860277697908342792) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 7231952416195958210572) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3277107) (lf 134155183489116) (lf 3277107) (lf 3277107))) (node (node (lf 778267) (lf 9298113862040845713436) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 105014769352746) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517260) (lf 91270471270436) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3342701)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 100060658843688) (lf 2214830097) (lf 2214830097)) (node (lf 13356277897) (lf 516144) (lf 13356277897) (lf 13356277897)) (node (lf 8255348851) (lf 7674692301558441803812) (lf 8255348851) (lf 8255348851))) (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 123159127523406) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712335) (lf 1098993770618060882) (lf 1712335) (lf 1712335)) (node (lf 114852675792889672658288700) (lf 1062947375842476080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7748434236364146507923) (lf 113254932774928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220133) (lf 1135020364117164108) (lf 16443220133) (lf 16443220133)) (node (lf 138003542139091) (lf 107761266884616) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 7674728343549600366652) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 10469310492) (lf 10537361547) (lf 10537361547)) (node (lf 1423172670715281436) (lf 1004418175020449804) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 9445746397716005126304) (lf 8117504218126684389388) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 819744752580083736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 8053686312) (lf 1335331) (lf 1335331)) (node (lf 129207314768011) (lf 909832140437930040) (lf 129207314768011) (lf 129207314768011)) (node (lf 2007157) (lf 129753378816036) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 954876381639639118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 7822284274044454305838) (lf 61026049810447) (lf 61026049810447)) (node (lf 8929206034056162730178) (lf 6789032397843495747592) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445872513900345000124) (lf 1062952873400696880) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268876933) (lf 123153356161040) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 8043735292514105196622) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 6567707499954620760076) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490077) (lf 9002920942854914785348) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569869) (lf 10469965852) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 909808494965243924) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 7674611227969055965204) (lf 7852630117) (lf 7852630117)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 1134996726765027356) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 11677925422) (lf 1368103) (lf 1368103)) (node (lf 51132727140421) (lf 1004413780731969604) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880247) (lf 7231970444888118886438) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 10200743952) (lf 3154255887) (lf 3154255887)) (node (lf 1369129474381430824) (lf 8265105215404137693238) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544200348022960848916) (lf 8117306057544056471560) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056415) (lf 13959299120) (lf 2056415) (lf 2056415))) (node (node (lf 14429659287) (lf 102264782405656) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136297) (lf 9298122900026426048596) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 7674611223571009454092) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162411) (lf 134153975529546) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730829) (lf 85769960652828) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 1062972118612672548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 107762072190996) (lf 16846266603) (lf 16846266603)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 1335372) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 12885524544) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300559) (lf 1004418179181199434) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980599019) (lf 11408900138) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907429036952849072136) (lf 138546786926608) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416606373) (lf 7896134310629814681664) (lf 12416606373) (lf 12416606373)) (node (lf 47834326425623) (lf 828737101985349640) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249050849) (lf 7748515314347014651954) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462601) (lf 864774699392434200) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 12818907144) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 8707691942095406694412) (lf 794719) (lf 794719)) (lf 3522871)) (node (node (lf 1319063) (lf 9298167905236374257692) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 860290894329774122) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16913375466) (lf 801730896981262372) (lf 16913375466) (lf 16913375466)) (lf 3228021)))) (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 954865381221548072) (lf 4362346521) (lf 4362346521)) (node (lf 14027366537) (lf 129755190755376) (lf 14027366537) (lf 14027366537)) (node (lf 8255332403) (lf 7674728330355460833316) (lf 8255332403) (lf 8255332403))) (node (node (lf 2885804043) (lf 927847087293972544) (lf 2885804043) (lf 2885804043)) (node (lf 129205167022219) (lf 14228062292) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618231379) (lf 15839256684) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067180221) (lf 909828284765110320) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83418980732527781374738436) (lf 8053686288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675520901284) (lf 116556286296140) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 120410684874907) (lf 111059801817096) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 7674755365147364638780) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 954848888546983964) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 1062954524816015372) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 129751768203276) (lf 942181) (lf 942181)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 927831143637172248) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 116556286296104) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 990896933730746424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936101522781798484) (lf 6936741474914936373286) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 42333143965709) (lf 1008919579315667022) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 7084387493895012302902) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 76974940848136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056863) (lf 936856480001851440) (lf 1056863) (lf 1056863))) (node (node (lf 14295474325) (lf 7084252369413516525592) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 8265105228598277226574) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605853) (lf 8707529812508821061644) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490079) (lf 9002947964452679057476) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663780156267462668) (lf 819740899189112860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 14966489108) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 9932505108) (lf 7852564517) (lf 7852564517)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 1597480) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 12214435894) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140365) (lf 14966882372) (lf 51132727140365) (lf 51132727140365)) (node (lf 70926621122617) (lf 8707745999584586399782) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892706443) (lf 85764591550480) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357227327522) (lf 8265069188806141919290) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704470319301) (lf 6936723444023752441864) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023615) (lf 14093533232) (lf 2023615) (lf 2023615))) (node (node (lf 14429642887) (lf 116558433779736) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 9298140915524447191126) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 882782497342357516) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309867) (lf 129756331606096) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939724) (lf 8043708243428550230044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 882796792805621798) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 115458653700116) (lf 16040943787) (lf 16040943787)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 119859653066816) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 990902975072010314) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315707) (lf 7453331375972059414570) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422773267) (lf 12885426192) (lf 3422773267) (lf 3422773267)) (node (lf 12685041813) (lf 9298086860234290741312) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 9127198728) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 129754318340146) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 981868287690899480) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399583387) (lf 666609717040283660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 7453367388276404027404) (lf 1843423) (lf 1843423)) (lf 3506491)) (node (node (lf 1269911) (lf 12885426216) (lf 1269911) (lf 1269911)) (node (lf 116561454579844) (lf 12819185706) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958095) (lf 891802890870849572) (lf 1958095) (lf 1958095)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 1597456) (lf 1204359) (lf 1204359)) (node (lf 6510092321) (lf 954868679756480552) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 1004411580500721714) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 108862657576996) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403029131) (lf 1135012670153392192) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 123159932829786) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 16375513183) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141304224653533) (lf 1062950674377408560) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86321931657363) (lf 1008919572671741968) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675520786580) (lf 1135024762163740748) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9224371956933029609626) (lf 8707800026287440527368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293461) (lf 120958896275516) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 102265050841116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 1099000914021089292) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 6125057704176870785044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 1008926169741606952) (lf 1466531) (lf 1466531)) (node (lf 59928820162635) (lf 945860937725395004) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980549845) (lf 882796790993518630) (lf 16980549845) (lf 16980549845))) (node (node (lf 9887797112474236461060) (lf 1008923975214694486) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1071961176664260774) (lf 864791192066850870) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 666607514862911496) (lf 51132995624981) (lf 51132995624981)) (node (lf 115457138689183988937637950) (lf 1098986069003108400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910035) (lf 10200875032) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 981897976518230094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057741) (lf 7453223273088327909388) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227941) (lf 134153572876356) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230797) (lf 864776895462899740) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010417) (lf 105014366699556) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 7231925398996240449556) (lf 6912794663) (lf 6912794663)) (lf 3539287))) (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (node (lf 56628540137479) (lf 12214796342) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928551661581) (lf 1062972120760156228) (lf 59928551661581) (lf 59928551661581)) (node (lf 1693423836756623416) (lf 8707800042780114944038) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 927837190347636870) (lf 100059182333968) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12282388627) (lf 9298167921729048674362) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 8117315064743311228936) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105473) (lf 14764703792) (lf 2105473) (lf 2105473))) (node (node (lf 31338296188949) (lf 138548666662936) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416639129) (lf 9298167939321234718810) (lf 12416639129) (lf 12416639129)) (node (lf 139103053717661) (lf 990868890009862156) (lf 139103053717661) (lf 139103053717661)) (node (lf 3244337) (lf 120960372670546) (lf 3244337) (lf 3244337))) (node (node (lf 270359) (lf 7896161312436369653788) (lf 270359) (lf 270359)) (node (lf 680003) (lf 12819152934) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 747687701318516772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178861))) (node (node (node (lf 79790579942186610048679940) (lf 14631067738) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 13825065036) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125265038) (lf 13960208464) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072701) (lf 134151828045866) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 14362001424) (lf 10403094675) (lf 10403094675)) (node (lf 16443138197) (lf 8043744292016778559552) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553853078) (lf 97865662087176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3252619) (lf 107764488110136) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278472) (lf 7896134288639582126104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 860288693293219852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 8707745985290935238668) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 1237135) (lf 14362001448) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 1098983323848310826) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040714415) (lf 11006246948) (lf 16040714415) (lf 16040714415)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 8191210140627507527822) (lf 95662612267048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 122608834625584) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105553) (lf 7674674287159932289060) (lf 2105553) (lf 2105553))) (node (node (lf 10268778629) (lf 16912769148) (lf 10268778629) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 983116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750412305) (lf 14093639762) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329366077) (lf 945853783786012720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 105558217064464) (lf 12013756563) (lf 12013756563)) (node (lf 16443187365) (lf 981897974504865868) (lf 16443187365) (lf 16443187365)) (node (lf 104576584825608357357961242) (lf 8707709954294892953608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 8707800052675719594040) (lf 3326211) (lf 3326211))) (node (node (lf 6107127827) (lf 7896161310237346398232) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311931) (lf 909804096918732812) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 8707773006888699510796) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497))) (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 15100813465) (lf 116553870311464) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385788735498) (lf 1062972119552196658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315699) (lf 8707800041680603316260) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 123158389325900) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 7084369475098456277038) (lf 61026184060967) (lf 61026184060967)) (node (lf 120410819158163) (lf 5460866824533992112136) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104127525053) (lf 945859281344233520) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 86321931657349) (lf 116556286296080) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 1135030259721961548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 6051198665889813790732) (lf 68725987057755) (lf 68725987057755)) (node (lf 3375389) (lf 111063828348996) (lf 3375389) (lf 3375389))) (node (node (lf 33537050976269) (lf 117658213859356) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 860290892853379092) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 7231871355800711905300) (lf 1990819) (lf 1990819)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 927848736091652124) (lf 11074084997) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 11677564974) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 1062954528037240892) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986798647) (lf 6936777503711955402790) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771370446980) (lf 123156242038880) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941189333009) (lf 8043708257722201391158) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 738665108900970504) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105535) (lf 990902974870536240) (lf 2105535) (lf 2105535))) (node (node (lf 10268893331) (lf 83570937102360) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 8043744303011894837332) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 6936723446222775697420) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211559) (lf 8707800062571324244042) (lf 3211559) (lf 3211559))) (node (node (lf 121508719763613) (lf 963856087936237596) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268019740704) (lf 1004418176631062564) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8255266859) (lf 103364025614356) (lf 8255266859) (lf 8255266859)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (node (lf 100067236438178) (lf 123157785346106) (lf 100067236438178) (lf 100067236438178)) (node (lf 100949364644900102929465358) (lf 14966898758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332443) (lf 882798990016774186) (lf 8255332443) (lf 8255332443))) (node (node (lf 82208726765350394861289480) (lf 116553870016528) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133603213598867) (lf 105561169952832) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098995421161226388) (lf 93467615510536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658034753) (lf 1099008059235991600) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345582600) (lf 9297996766251510611992) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487963) (lf 105012487651336) (lf 33539064487963) (lf 33539064487963)) (node (lf 1135028616763703452) (lf 7453313345080875483148) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3309875) (lf 134156257230956) (lf 3309875) (lf 3309875))) (node (node (lf 778263) (lf 8043744272225569259548) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 860285396771553322) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590604) (lf 8117315080136474017828) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 954863182198259752) (lf 4362346525) (lf 4362346525)) (node (lf 1712327) (lf 1564720) (lf 1712327) (lf 1712327)) (node (lf 7852679251) (lf 103365099356196) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812045835) (lf 1008906383028650038) (lf 1812045835) (lf 1812045835)) (node (lf 102816082649227) (lf 13825409102) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206735) (lf 14765514844) (lf 15101206735) (lf 15101206735)) (node (lf 114852675792889672121417788) (lf 846777889042399280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 116553870311440) (lf 1220629) (lf 1220629)) (node (lf 16443220117) (lf 963886874261880908) (lf 16443220117) (lf 16443220117)) (node (lf 121510733439131) (lf 8117450172732132589576) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260685) (lf 107764756545596) (lf 3260685) (lf 3260685))) (node (node (lf 12550643867) (lf 837755296490520604) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656265465914) (lf 12818939916) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1153045214564843680) (lf 8707800028486463782924) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195205))) (node (node (node (lf 872488965) (lf 864780748853870616) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 138546787221544) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 945860937456959544) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867093) (lf 134151425392676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 963883580894396494) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 864786794020339758) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8043744303020015894674) (lf 6936606350433440595976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445872513899808129212) (lf 1098981670956531760) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117108257235077) (lf 85772107743256) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669491) (lf 8265096221399022469198) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 7231790286609372577804) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522845) (lf 114362363281476) (lf 3522845) (lf 3522845))) (node (node (lf 85837127537679366701088780) (lf 138548935098396) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 945837291984273428) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 801722100888240148) (lf 7315693637) (lf 7315693637)) (lf 3162451))) (node (node (node (lf 13221601413) (lf 327715) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 138550143057966) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 945863680263340100) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577650871) (lf 7453331373773036159014) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 864774695634010128) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 8265123229802647207990) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 6272640657369000624136) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056383) (lf 990906273405468720) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 105563317338136) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 8265123246295321624660) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 801717702841729036) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195179) (lf 9003074068540780544074) (lf 3195179) (lf 3195179))) (node (node (lf 6936696433977169445004) (lf 1134992876326453276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 1098983323445657636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726091) (lf 8707745989688981749780) (lf 15906726091) (lf 15906726091)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 622659) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 113262583201856) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 13557555274) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980599003) (lf 990885382684278826) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 11677319184) (lf 1204243) (lf 1204243)) (node (lf 12416606357) (lf 8043708263219759530048) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248672278) (lf 846751500763267080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050817) (lf 107764085456946) (lf 17249050817) (lf 17249050817))) (node (node (lf 101715631349909) (lf 9298023787849274884120) (lf 101715631349909) (lf 101715631349909)) (node (lf 67623924949035) (lf 9127583752) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 7231970430594467725324) (lf 778331) (lf 778331)) (lf 3277113)) (node (node (lf 1319055) (lf 11677319208) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 882810541734133802) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927727) (lf 828752495148138532) (lf 7449927727) (lf 7449927727)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 13086851107) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 1008908577555300392) (lf 6509830169) (lf 6509830169)) (node (lf 1613961) (lf 134153237332016) (lf 1613961) (lf 1613961)) (node (lf 7718199347) (lf 107763145932836) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033287691) (lf 963875884313002048) (lf 5033287691) (lf 5033287691)) (node (lf 837765199679471754) (lf 138552693194836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 15838576735) (lf 50033618214931) (lf 50033618214931)) (node (lf 139105067049149) (lf 936849882931986480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182981044251920580612) (lf 954876376337989648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675520901268) (lf 1135023662652096588) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9224371956933029675210) (lf 8707773004689676255240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490065) (lf 111063291478076) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 1134992876326158364) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 1062926485121916940) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 134149814779916) (lf 876647) (lf 876647)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 89620399194136) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 1135023662652096552) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 1062954527768805432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664576213) (lf 801731996492890150) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887580933094851559428) (lf 113260637388878) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 9297996782744185028662) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 8117197971152999383048) (lf 1744981) (lf 1744981)) (node (lf 1007711) (lf 13153894448) (lf 1007711) (lf 1007711))) (node (node (lf 14295408773) (lf 8264843990133075312664) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 963883578008715342) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767885) (lf 6125057699778824273932) (lf 53332555767885) (lf 53332555767885)) (node (lf 3522847) (lf 115461874925636) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736230924) (lf 819740902141902876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 1062954525352886292) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 990873288056373268) (lf 6778560549) (lf 6778560549)) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 138549404860456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 113261912113206) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928820162573) (lf 990899676537126980) (lf 59928820162573) (lf 59928820162573)) (node (lf 1693423836756623476) (lf 7674755353052736733222) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 11745222791) (lf 10469212176) (lf 11745222791) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 954865383637680186) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 117112149942421) (lf 7231871349203642138632) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958111) (lf 990907372917112880) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 117657945423896) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 1008923972329013334) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218709) (lf 909804095509233676) (lf 139103322218709) (lf 139103322218709)) (node (lf 3359023) (lf 134154378182736) (lf 3359023) (lf 3359023))) (node (node (lf 8117414155484147122316) (lf 8265069172313467502620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 1004411579695415334) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 120956211920916) (lf 16846250187) (lf 16846250187)) (lf 3514795))) (node (node (node (lf 1122313) (lf 14227767331) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297862) (lf 1062960569982378058) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250203) (lf 107763548586026) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 622608) (lf 5570256915) (lf 5570256915)) (node (lf 16443220147) (lf 7896161332227578953792) (lf 16443220147) (lf 16443220147)) (node (lf 1108007568553951430) (lf 990866690986606600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 134152364916786) (lf 3162371) (lf 3162371))) (node (node (lf 720660063086346376) (lf 1008889885857775640) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260044443) (lf 860280996711710732) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 7674728317161321299980) (lf 1827035) (lf 1827035)) (lf 3522875)) (node (node (lf 1269903) (lf 622632) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 11409285162) (lf 1630279) (lf 1630279)) (node (lf 1958063) (lf 909817289648767012) (lf 1958063) (lf 1958063)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 105564055535632) (lf 1335431) (lf 1335431)) (node (lf 10805813401) (lf 1008911876090232872) (lf 10805813401) (lf 10805813401)) (node (lf 50033081294923) (lf 1004413779524010034) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662515) (lf 7674755351953225105444) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 113262784528460) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 138553095848026) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 16376389748) (lf 120410953392339) (lf 120410953392339)) (node (lf 141304224653501) (lf 882808885621522480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268876947) (lf 113257751363600) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 1008926169741606988) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 115457848393736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326229) (lf 129754989428796) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 1004392886789505044) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 738671705970737172) (lf 1990891) (lf 1990891)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 878301993364799516) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1135030259721961512) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1004418178241675324) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554908754132) (lf 936839987327270950) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85771370446980) (lf 1008923977362178134) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260750) (lf 9298023804341949300790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 6936642379230459625480) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105595) (lf 13288128560) (lf 2105595) (lf 2105595))) (node (node (lf 1677910023) (lf 819738698689347608) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 9298140911126400680014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555702301) (lf 7674584201973245181964) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260709) (lf 8707854102468317904964) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730843) (lf 7822284264148849655836) (lf 121508719730843) (lf 121508719730843)) (node (lf 96716463925156082222497824) (lf 1004400584444756004) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 7674647256766074994708) (lf 1925227) (lf 1925227)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 138550679928886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59929625468941) (lf 1098986074036666436) (lf 59929625468941) (lf 59929625468941)) (node (lf 1693423836756607032) (lf 134151559610406) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 26939175837705) (lf 102258474024976) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 927847081589702720) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 765686706665242632) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658067577) (lf 15838576688) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 7084333434206809341976) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 105012756471820) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520916) (lf 1062926485121531916) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3162419) (lf 129756465823826) (lf 3162419) (lf 3162419))) (node (node (lf 778273) (lf 8043735265026314502172) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 11140849702) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 6936723459416915230756) (lf 1941613) (lf 1941613)) (lf 3244397))) (node (node (node (lf 9739988966106397196292) (lf 15033720928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724719606218145828) (lf 14227767372) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8781650092016033906830) (lf 13959422032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727732084845) (lf 828760191729549360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 14630469648) (lf 12013707411) (lf 12013707411)) (node (lf 12685090981) (lf 8265105220901695832128) (lf 12685090981) (lf 12685090981)) (node (lf 9076798001593970114710) (lf 101164197019656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 8707746009480191049784) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635262088) (lf 8043708241229526974488) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150619963546) (lf 860290892316508172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 9002893890470824935436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375425)) (node (node (lf 1564823) (lf 14630469672) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 105015708942384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958125) (lf 990882084149395492) (lf 1958125) (lf 1958125)) (lf 3539321))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 927837185984806952) (lf 1318945) (lf 1318945)) (node (lf 14027382981) (lf 114362027737136) (lf 14027382981) (lf 14027382981)) (node (lf 140753462198480) (lf 101166076067876) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 83572078723204) (lf 16913031292) (lf 83572078723204) (lf 83572078723204)) (node (lf 10994736881380318601250) (lf 16912449612) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53331750395921) (lf 14966997074) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329235005) (lf 11945787440) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 927847081589604368) (lf 14161240211) (lf 14161240211)) (node (lf 16443187349) (lf 1008919572671742028) (lf 16443187349) (lf 16443187349)) (node (lf 104576584825608357357895706) (lf 7453367386077380771848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 115461069619256) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 8043744270026546003992) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1004413776973873164) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 9002920912068589207564) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522881))) (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 117653516156968) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 860290895269298232) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 115459727441956) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 13087211596) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 819750794793762862) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 6051162634893771505672) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445872513900345131228) (lf 12616958000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537345173) (lf 981902372551442448) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 138546787582028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 6272559594774731063308) (lf 53332555816989) (lf 53332555816989)) (node (lf 3391773) (lf 8117477227315245695044) (lf 3391773) (lf 3391773))) (node (node (lf 51129237020685) (lf 119857237147676) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 882786897200971796) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 91269397528596) (lf 1597603) (lf 1597603)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 1008913529384468508) (lf 13221568645) (lf 13221568645)) (node (lf 1315106069256880132) (lf 116559910174766) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688525) (lf 1098983325056270396) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 7674674288259443916838) (lf 7986667575) (lf 7986667575))) (node (node (lf 10470137988) (lf 1135030262339436640) (lf 10470137988) (lf 10470137988)) (node (lf 35737416622097) (lf 927841586850152502) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045589) (lf 7231862342004387381256) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056439) (lf 1062960569982206000) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 95667712540696) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 8265105231896812109908) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 7674593209172499939340) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375401) (lf 120959835799626) (lf 3375401) (lf 3375401))) (node (node (lf 103914386137229) (lf 981870486714155036) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 12819136548) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181262891) (lf 7305793440084505690132) (lf 7181262891) (lf 7181262891)) (lf 3539291))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (node (lf 95668720124038) (lf 12483231802) (lf 95668720124038) (lf 95668720124038)) (node (lf 100949364644900102929432590) (lf 1004417079669555274) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255135803) (lf 936842186350526506) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907356971112272592904) (lf 123151745089552) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 1135012667535753280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 8117333079141820743688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8657838145) (lf 7674692309255023198258) (lf 8657838145) (lf 8657838145))) (node (node (lf 84122774184073) (lf 864774696439644184) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064422427) (lf 882780300131205128) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232471708) (lf 7674674273965792755724) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3359031)) (node (node (lf 86441664369572614215221262) (lf 8265105201110486532124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565911115702338) (lf 1004400584847409194) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1639378441399468108) (lf 765702099828031524) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 100063611633704) (lf 6509830173) (lf 6509830173)) (node (lf 1630345) (lf 778288) (lf 1630345) (lf 1630345)) (node (lf 7852679219) (lf 8707709969688055742500) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 1135007172595253302) (lf 2885787659) (lf 2885787659)) (node (lf 129205167055019) (lf 138552290541646) (lf 129205167055019) (lf 129205167055019)) (node (lf 1843409) (lf 14764728412) (lf 1843409) (lf 1843409)) (node (lf 139105067245789) (lf 882806686598234160) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46731190542357) (lf 117653516156944) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443023509) (lf 981901273039798348) (lf 16443023509) (lf 16443023509)) (node (lf 138003542139083) (lf 8707745983091911983112) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293453) (lf 8707746011679214305340) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 864776894657396764) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656064114716) (lf 9396019212) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 843877) (lf 9002947933666353479692) (lf 843877) (lf 843877)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 89620398833688) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 954876376337989672) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 12819300408) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936103172250681444) (lf 9003074047650059616292) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559947) (lf 981897979403911246) (lf 15944059559947) (lf 15944059559947)) (node (lf 91277957943850287122169870) (lf 8043708253324154880046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 7231754255613330292744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445872510601273245884) (lf 891820483057057840) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14295441557) (lf 6715317487938654404632) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 9298113889528636407886) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 7453151215494289850380) (lf 68725718605901) (lf 68725718605901)) (node (lf 3359007) (lf 8117504248913009967172) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 783712102170083356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 12819005460) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 846758097833033748) (lf 7315693605) (lf 7315693605)) (lf 3277139))) (node (node (node (lf 11074183301) (lf 1335336) (lf 11074183301) (lf 11074183301)) (node (lf 25841275035655) (lf 102266795671606) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535388872717) (lf 13154902084) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805928128694) (lf 7674728331454972461094) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5301985295) (lf 954846689523597328) (lf 5301985295) (lf 5301985295)) (node (lf 32439284424723) (lf 7822284280641524072506) (lf 32439284424723) (lf 32439284424723)) (node (lf 134705007206611) (lf 747672308155727880) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023663) (lf 1062963868517138480) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 10201169944) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 9298167936022699835476) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766869) (lf 828739301008605196) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244331) (lf 115462680232016) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 7822347314543632957468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 1099000915631702052) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726059) (lf 111060607123476) (lf 15906726059) (lf 15906726059)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 1597516) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 116561118134336) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 13556768842) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980598971) (lf 1062942977795948586) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 12214255632) (lf 3422724115) (lf 3422724115)) (node (lf 16443187379) (lf 8265069192104676802624) (lf 16443187379) (lf 16443187379)) (node (lf 12618104422856248573974) (lf 882780298319101960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105569) (lf 114361155321906) (lf 2105569) (lf 2105569))) (node (node (lf 101715094446217) (lf 927825091357147160) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 14966390792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 103363488743436) (lf 778327) (lf 778327)) (lf 3359035)) (node (node (lf 1564833) (lf 12214255656) (lf 1564833) (lf 1564833)) (node (lf 97926681115943859833552900) (lf 945860936517435434) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449731119) (lf 846766893926055972) (lf 7449731119) (lf 7449731119)) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 89620666875920) (lf 1597573) (lf 1597573)) (node (lf 4362346513) (lf 1135009369000722472) (lf 4362346513) (lf 4362346513)) (node (lf 1712265) (lf 860288695843356722) (lf 1712265) (lf 1712265)) (node (lf 16577896691) (lf 8707745998485074772004) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 1008911880586788928) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222141603906) (lf 15839518828) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141304224719085) (lf 12348489776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981046450943836164) (lf 963883575726948368) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098979476094877844) (lf 981902372551442508) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8191345281055680184474) (lf 114358336749576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178773) (lf 114361826410556) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 95667980976156) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 1062972117002059788) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 8707854071681992327180) (lf 942183) (lf 942183)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 107212853018652) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 981902372551442472) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 1098983324787834936) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980549875) (lf 828753594659766310) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887797105876965343236) (lf 1135020366734786638) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 864791189114060854) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 8707493781512778776584) (lf 51132995625029) (lf 51132995625029)) (node (lf 974959) (lf 990899676335603760) (lf 974959) (lf 974959))) (node (node (lf 7822122132367603810436) (lf 702645112806801432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 9298122896727891165262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 738667307924226060) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178789) (lf 120959433146436) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 7822257242551085383708) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 1004393987374891044) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 1062930883168043028) (lf 7449927719) (lf 7449927719)) (lf 3424599))) (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468997) (lf 1062957277017636932) (lf 59929625468997) (lf 59929625468997)) (node (lf 13872528070710259515448) (lf 8707773021182350671910) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 864776894657298448) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 9298113878533520130106) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470319253) (lf 7453232278088559411208) (lf 134704470319253) (lf 134704470319253)) (node (lf 1958079) (lf 1062964968028782640) (lf 1958079) (lf 1958079))) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (node (lf 11511308769138242404392) (lf 9298167937122211463254) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 123709890928797) (lf 936825693676109836) (lf 123709890928797) (lf 123709890928797)) (node (lf 3457327) (lf 8707854109065387671632) (lf 3457327) (lf 3457327))) (node (node (lf 8117414157133615890572) (lf 927827293198991388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 1004413778718703654) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 129752305074196) (lf 16846250155) (lf 16846250155)) (lf 3539297))) (node (node (node (lf 13745036271623) (lf 14227767363) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786647049) (lf 12885884992) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191291231262545068174) (lf 1062972121162809418) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250171) (lf 114360618450986) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 13825064976) (lf 5570453523) (lf 5570453523)) (node (lf 12013838485) (lf 954868682172563520) (lf 12013838485) (lf 12013838485)) (node (lf 999917328870719638) (lf 1098953083654111240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 7453367412465659838520) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635278484) (lf 83570937397272) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010609527555859234970) (lf 105012756086796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 107761535320076) (lf 1827031) (lf 1827031)) (lf 3178813)) (node (node (lf 1564827) (lf 13825065000) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 14966669354) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 936838887815643172) (lf 16040943823) (lf 16040943823)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 123156241842192) (lf 1597575) (lf 1597575)) (node (lf 12953329821) (lf 105561169854504) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 1004417078058942514) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880275) (lf 111061680865316) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 116559171977292) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 15033368672) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 1062970465587028060) (lf 133605092925651) (lf 133605092925651)) (node (lf 141304224522429) (lf 891816085010481200) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 117108257235091) (lf 1135020364117164048) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 119854821228620) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 120955406614536) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 134153036005436) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 10469605404) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123837) (lf 860280997248581652) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 90169885884436) (lf 1925315) (lf 1925315)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 837759151358033948) (lf 4630814725) (lf 4630814725)) (node (lf 1315073083908046852) (lf 100067235512366) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132458688581) (lf 12819333180) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023543) (lf 11140464678) (lf 2023543) (lf 2023543))) (node (node (lf 85771370446980) (lf 1008926174237950042) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 954863182198439990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 7231790284410349322248) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105591) (lf 1098987168514752560) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 864774695634141208) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1008919574282502222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 90169349013516) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309861) (lf 9003074065242245660740) (lf 3309861) (lf 3309861))) (node (node (lf 88521223348365) (lf 8265006121918684200988) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241712) (lf 882810541331480612) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742795) (lf 97866467393556) (lf 7315742795) (lf 7315742795)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 105565599039546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 1004418178912763974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056315) (lf 801734195516145706) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 105557411561488) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824083) (lf 954868679756578880) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 6567806576947399835656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8658067553) (lf 16375513136) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330320810210796666888) (lf 7084369463003828371480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 105565532897432) (lf 105015977697340) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008927827197329564) (lf 6936777489418304241676) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195187) (lf 134154512400466) (lf 3195187) (lf 3195187))) (node (node (lf 221207) (lf 8265096193911231774748) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 14966636582) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 7231871364596804927524) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260781))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920724719606218145800) (lf 14362001484) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1712209) (lf 14966980688) (lf 1712209) (lf 1712209)) (node (lf 70926889558125) (lf 846774590507466800) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 15033171984) (lf 14161191059) (lf 14161191059)) (node (lf 12685090965) (lf 9298167925027583557696) (lf 12685090965) (lf 12685090965)) (node (lf 1794139) (lf 7231970428395444469768) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 7674755362948341383224) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 8265069170114444247064) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 846753702135431180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 7674755338759085572108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408193)) (node (node (lf 1826967) (lf 15033172008) (lf 1826967) (lf 1826967)) (node (lf 14430101703) (lf 105015977410608) (lf 14430101703) (lf 14430101703)) (node (lf 1958097) (lf 1062939679261065252) (lf 1958097) (lf 1958097)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p25101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34401543ed87aa0fb281ec017018d40ee2b586e70afd40e66da8ea9034a356a81bd037098212f46e550379ba6132479a44af87c612ba6d3ce510992369a333c5392049124e11a80c7001e09a20edc6e30ade199c24987bd0f7e202c40287cb0f6a15fc0ed84eca06b1b8c29c895f041e40ce3eb81af0e5b1e24396502584364092333c1870cce124c28250318cde0de2681c28f06f1160e2b58582998717c42d44cbd876a052419b4cad841e14e432ac56b0dc615fc32a8a098f9e1fde3fc87f692bf15ac10785390afd24f64af8a09127e0d1c49e4a0986a60d34504495f86aa0d2c1a8895e994b32b465e81a90356329265eccc3034a32d2656ccbd195a069c681502f80d240b60218086a05716a46788fc09b0f110422d8d86a0531afc36386a692d70f5401e81151ff60fb2257c627095d25164b58944943f287c4d54ed99d7636e425f8ed8a04f08940bb44af821212ba812c56b0dce15fc7e383c295770f842ec85a8943f29dc1c18a66941f007c134437b87660dea4b5c96b069e0d14507496b943e0d2455d496180a60fca4a2c961128a0d0c4b54ad595aa08740f981d0a04703fc2585021808604dc00d8086a03f01a413444ab8aea15dc25542d584660b5256ac21d02e527864f08ad507062bda80ec66f06f53f063748fc09da31bb41e64ec987c612ba75fcebf1d92118c7684265846e099280dc3b104460e7c1e6501981960ac21bec3b306f9405e1d9866f06f940562ec80a905350afe1db82bea0270ec410f83c8a02308c40478284a01f0aec806c5f90b510fa61ea83e8a01708c4047828a8b1b123c377858ca01335a40ae8d3087a31bcc1e85007a00e40246bc84411b2d40268039009087e35ea804c445200f36146c184571ae53c9e229844f087a3c9a655ccab19d6037c6a74cab81c2038c6555005829613e2381c3d90b8e1c0c7ff5003888e110c79e47af80721eba800c1e903e605d27ffc231012e0a2a3d7c5ad07dd1e4e3e487928e371f2438d42458b6608b43d787ad0fca1ffc39e87e9048a3ff61aa86309ff71e5438ec77b0e393fe602980c69fef1bcc11383ce9feb0e8437683ce9fe71b841e04ff187aa11342d683ea9fdf16ac34285e49fdb16bc2e08231011e3ec41448feb8f421cda7f4c75d0e2d3f963798fe49fcf025c144475d8ffe1d727f2c573044e163270cce190b6616bc79f4e199c2e16ac70c4ddf84ee09cc6ef417d9be209bc71d417982f207ac0be478d825e13a2383c10909650c9e1d6832680fb00cc1f5807d0e0e1e327e2c3a91f893f8e01983ea9fc30f7c03680d908093f7e1958f309ea33cb422b8f509fbb3cb422d8d889fb7012c0634fd9813e10ba7ebc77d0eab202c3aa4fd19b3a09bc6d14f738f9a1c9e40287269e8b052c0bd4cf18cd619a42d442499bee38f41378cf0818f08d412440c3818600440634267846e099a798c2371ee5389676784411d8136366c68f311fa23c8a6c6ce25088611046c64e259e8a116c6bf4d1184de3892684cd091a3611046884fd587620f427e9c1830a0d3f4622484411ae911e62bc80d908f13f3e04f84329f9b342468d845b19613f2e7e58f3108b236327e5c45708ba35d27abcd8b1eae116c7974fc98ad6086c7e285811f8f1e143e9c7d50fa53f1610d83c481f3012407c802a9f870ecc33b8fc18be21b620ebc5730aae16220eac1d503d2075a400c4c901de045a03fc26f048601fc39cc7390e0f20043834fbf8bea181a7dec041017d3eee0ce85649f7308b439b82449f6f1f7439d4fb58f66202c38f46fb8df61e3a7d9c6f70f153ec61168037048d3ebe2e085e08e3308740bb46ff8f221bfc38c81169f5b02f40db81bf04093eae1b982049f530fac2f28fa78f1e1f763f987dc9f4b1a143194fa3809202fa7d0c6ff0fda18ca7cfc22d048d1e7e3cf87ff0f153e762df85e09f3716c401e84c907dd3e6630085fd0db13e5e26080f1022d3e562d982469f2719340aa84f89f23083c0f3857f0e5e202c3e54f8f822e3e3639e8f8b8fca1c627c4c73b0df71bec3ee85e09f0f05043208f8582c6196c7c1c7230faa1fea7c0c5f30c0d3dfe2fa82be8ecf0eb409f86430652196c3b3880b0fe93df633685189ef7027405e4f7983e207ac27c86d9093e175c2d447978ae616322f3c3e10f2d0cbe197806f04d1178e2f385910bc537a62df84450bc91e5e2ec80a9086103ee33b837881f303ec07c820488f317ec23c42bd876e0af23b0c57908f11d2e3b0874a8ebf1ffc3cf46f78dee1e5a002c00500061d7a357c6e90d5d13761ee84dc8f4b17042df8de88f431ffc3a546f98df21e823ccc0050002170414447638dfe1eba3afc3630c1e0b5a3a9c6ff0ec51be637c87988e8b1d14400875e8e07108438187528ec31ffc3ed44dd89ba0fca15cc3b705711c0e38187a48e9b1d14400874c8e871ffc3a1474f8ec21fcc3a74f778fa21c4e3f3871282a7053c0a9802a829b05440a6802a9eeb051c0a2802a879f0ec41e74f7380e609a27b8c393043e0f3a1e1c3a907853dbe0f581f303a53db610e814902f53c067b68f0108b63bda7b6c44908863bf2121c22d04853dae36286bd031a0dea692c06b00de081265cc04d07e5329e6538cb9005a00c46924cb9994e32e401b8ca4994f00bc01a803b194d3da67b48d9308b23d827b4c45b08ae36427b3c21b0781) (q (ReplayFast.packedGroup 6 0x592869c6bf0d8e1ab2868c7110fc5433e2218eb8a19b192436c50cb883a11962f78464a19319cc1bd86218c421b62863c21f218b1bc41e750c38f0a1f4c2c150c18cee0df285fc3890dc20f0a85ec20b216e42ee1c385eca173032c16380e8a16f14fc36f8580a16b1bb482450b3830242c63318370a15f173c14b50ad87861a34855c7e50efd42a63bd8504a14f049408d802aa14b116c07350a38f561aea850c49d2009427e2c1905b02c542763a08794a1373ddc2c1472387821c8c0b1509988fe161284bc6790a393e4628e851b093a159a322c14309dd17b63318181075614fc36f820f0ad61f2c3e6876f0e4e1f941b8836f035e06c4346868b1f22023c2e0860f01de02cc2f087db0f421d742cd828905aa19142f68732a12b052419d42e58ce60644172837e8e5b1cb440340e584de0392849c1870a0d42460f681fb02e9423e0a4833ca11b01a41334559844215642c5508b84421e5a844c18f0a35421e0c185330cc2141a842cfb11f6e1792841c21d0252073a840c1990cf2146a83fc10f035d41f61ff847b0d9e13ea83dc7150f0941e62ac9066a0ef1b9c1e150758dce0f0c839cfc70b0141c60a48176a0df027c062506d889a354a7b9c1b11ee61602835c6f50f1541a61a782c907791c8e3918784a0cf08842c450658bea0af282ac5fb057941462f782b09db340dc76c50458cc21412709c4431c2540660fd817aa01f1f943e643d187620f42801c7050f95019e10f8fd480cb019403382049fe7088c7ea4fe783ce1aea7f1c019010d3f4e2d890509f970ffc27d47e78cc21f9a7e4c0cd01d53f066f885b11c013eb636f8fa98a7e41827cac5f505753e4634585ab0d193de611c8f78856f0edc15b4f6780923eb27abc56b1f21377e1ea8fa89a0708dc82a41db8c82076a4a2c3b7201d01f61ea807c80ff00c403f493d846e41120becddf02f915fe371857e901f0ea47e44767869a1d9a406cfcb1ead202e1db8d029013112480147af88b61eba335c66b1f811c0e04b8702900b0ebc80c4803927a2512400c23719e11ffe1d48ff28ff30f547f147f38b8e3f9a3f6c6f10c0d1f9e2b68fd28fab00ec7ca47c98b663e7a3e2c03d10010b4611982d0847f08b411f43c587520f12157c3af055d0a1e1188286851708c4145428984620a22212c3d9084916062b5858086530eb4194425d845e097212fc22f04bd0ac61d782b0855b0ebc156442187b21082192c3ad064909061168240850b08c414242d784660b5a169c23305a51e261d48f6687830ea41e043bf87520efa1dec3a907790fae1ea83ea87cf0f541f343ef87aa0fba24cc3db09310fee1eb83fa87fb0f5c1fe449787b6125a283c56d0a0d11962b884648e631e2439847878f121e1a3bac7890ee91dae3c4876a83cf1f540f3472b8faa1caa3d5c7d50f551dee3ea87c48e2b1f5438a47238faa1c8a006c77b00191d063bd87408e231dec38847018f921c02387c7c90e1d1d5e3f387568f631fe43d847b78ff21eda3f2c80510051efe40287be8f4f20143d3473390161cca382c80b0e091ef640587bc8f67202c3d947a990161ea23b7c80b0edd1f663f287ec8ef31f943bc476d8fca1db23d1c7f30f451d6e3f9875a8e171fcc385459b8ffe166a37ac7ff0de91eb63ff87ac8d77203c35d4735901a1aea399c8090d75166e3ec859a83cf1ccc0f347318e6a079a397c73103cd1c1639781e6801b1c1400647018e02003237ec6fd00191bd637a800c848f08b42d58246a0c7014426d83f286df0eac1b7437187560dc2282c56d0a0913b62b784ec89df15bc27744678ae2119a211c3d90845107e1ec841e89370f6c24d50618ad615fa2bec56b0af940ee10d903aa0630ecc8184f7d8aea3df22c6c5730b193b461d88ed087a3089c1e8501f846e407a65cc3dd197125861ee8960a00b15dc8024abb84722aea80ec3b32039408e1f19022a0370d7480d505f8dce3f127ffc5c71ffd3f661f08fd88e0f189c3834fcf87c23f3a7cdc3d51f353ec62d78fb083af08840eb4f7f876e3dfa07dc3b301f50aee1db82ba85830edc160447d8af211f214ac23905290a6611c8298852f08e414b504187c232e228ac5750a290fce1ee83f2886b0f8421a442f87c210ba216c3e1085911de2bc847688eb15e423a447b8af211ea19cc3b506710cf61da833c867f0ed419f437f87660dfa1bcc3b306f10dde1d9837684d308dc134429b84720a6a259c3e3096512b61f184ac84c708dc13144fd8aee13f227dc57709f513e62bb84f8866f0ed419b433b876a0cea7b8c3b31ee10b9e11d82e6853b08e414e440587be1012218c3e1086110ce1f0843289630f8c25844f58aee13d227bc57709ed0f2e1d883ca879b0ec41e643c987620f222c4c5730b1114762ba851c8a3315d428c45178aea145a28dc5750a35161e2b985868b0b15cc2c2458b8ae6162a80ac3df208112ae1f184aa941f08e480a45a78b4e283a7fac21f1fe93e4e2bb8f92865f08dc19744dd80a2137282ec16120b71f3c390c7f90e41416601e83eca0af045c7fd83ec8e931fe43a450558296407c0ba47b98faa1ee23b4c7f90ed1414e0358204a0a318c4827c3ed0f261fba826c0ef12d51d1e3aa8746a097087c1e7504984460f3a823c71b0fdd4116035903f04cd410e2f485a8856f1b6415b8204a08301cc202503f81aa) (ReplayFast.packedGroup 6 0xb2c3ce83b707622f3465082f105d6458c6238c37182a1fcc5fd42cb85f22f1a0d8cbbf05f2317208cc1190b6a313a08cd1670f3a0b2c627803f02322e245b884bf03622e641778b7b04da462a0d8cc4f059604645b89167171212fc0788b5d007e0ecc1da83b10c1a1d6c12187fb0e7e1cf438d87d9022a045c3188633041206c23adc79d04d62dda08cc119175d182e01f860b0485046608c84bf0992322c392c0210026030208cc1190c161bee01f918a8c171d6c3ce44e78df60fba08ccc2b07660ed408c860905ce03b41da83b106be055c4b54119868200fc8b3879d076a0ec41af815705d204641358c0901e204547c5873d0f9104661d983b1048630cc39f873d18761c6c3ec81190c660e1c1c48a1086df03b48d041b1869a0d4c0d88387156506c63159167059a0ecc1da83b1069a0d4c5598ab90302139c28f81b10e4a1dbc1b790dd0c1618ca619c2430e6e1eb407887fb0c1a15bc24c4c2b85de32623fdc243012b183426080f107b61e7411783a70e6e1cfc39e87ad0e361f6424c849b1f2e045431886330c82050433085330306082436e865b1f0e1fec02d877b03ce1bd404a8506982f13043068fa4859746542ce82ed05e60b2c5c08c2923122fb461c8bfd8f3a0edc1d88c030fe70a841dd8a4285970bb43ce803f05961fc43a082430eb709ac1368bfc85972e3417982ed232a167417d9167059a46bc8d8918905962fcc61f86090c66012401f879d045e1f2434387370f423034150875b0fe630cc615895d839241ba3adc79d076e0ec41dd82a112ba04bc55542cb807e1e7460b8c4717f609b4121873b0eb630541dd82a1059546261d983b7231146c68b382fb235e46543048631193146be64c84bd190546b60098021017d46ae1d983b70b9e46228d4c36300051be637c84209f6f1a247db4c17986e0bec60b51a7848642741f551a5801e468e00c80c0a34303c4645c3b3076a459c173861d1915467e0ce80bea33b0d341a98a50a2fb0ecc1da83b722fa0a528cdc7690e5d46661db83b1232f27b416389f2a32b0ecc1da80fd05cd464e7c18160a3231a1c3194ac986862b228c7c6a10c794636264904ca317436c1215189813a0a728c3cf891f3d46161d983b723071764054829c8f731ee435d4bdb8b8e10823cec79d17b5460600783f2a2ff004c1f94fb98dea3ee23cec3b5076e09923b1c7630f391c06380873ea2fb00641314fcf8b9a3f3a8bdc67b0c6612d41f94fb78b5e3e7c7db8de8a2f3006405f5177a1be06ba8bac5091f9d45ce35281cb074945c60ce83a4a2df067433d83a492bb0ed41db83b1154a0d344ae516d874626728b5c61b0c7945a626c8cb8a2cf0ecc1da91658212189c17340038002000c145874f05ad45661d983b722b1458e1d983b7215d45861a3834522c11d9630780ef22c60b543b2875d0e361fa47fecffd0229458e1a4834b22c304548238630a2bf023c05c515d86c6456e2e0900a8e171c2c39d5159813a0a528abc03b022a3e3412151558c2a03dc24c51538fb21cf28a8c61b2045453e24690d8a29b0eac33187328c4b08e411b82ba8c431894310468d8cc61a328a5c03b047d4526059820b0361451e0f9851c88cb033c232514588b6372a8a1c14b02e94506320814109dd0f2611183c88103020439c8242a27f066433c8518a01f1b7c807507ba0f60f1286ec1810cc60dba379c2270de5383e10c848521b913b60a0864109d934167078d0504ee3aaa89ec2cd0c560c6289dc5b507d944060c0838722012c7e2928b1ea2034404859476b8b060ca43b587d6a24f053401582db067503e604e823901f1401e3788fd49ed30d348934329869a04fc32183289013401c4048f691e492a7689d8a9d0a4e26b289dc5250a7e269a89cc21502c544de3208656a24f04fc893410783120732081c1070206081289ac4a50ac544ce7a48d9308863ce2898c49d09e944be091802aa25b42540a4912b85e605da894c53b0a7a14d44f151278dc6427e10a909ea24b06341cb81cc8aaf08842ab8586925744944958481123944962438483167d448e1d9818d040944860c6837ca23f19cc33b85a8a23b04a40ba50e9853217dc874511b8bf6036423d46478286191a80bc09d1faf173c14c42af9fae0aba1cdc39b202d41de10d9076a20344040d85119819a082c24290b71eee03a2096c0d504c20afa08fc11f025a00aa84dc219213603aa88bc49d09f1442e2fd910aa22b44040d751138282079a888c537042a403a887c15509f5403e830900f0d15443681f82bea217036415f5109831a0742323c647064d441e23c8a0f20a943fe87f81628de71bcc2c5510583ea1d82881c72d036144063958772a1ff1c8439750fd80923dea87dc72d0d1543e60a58fcaa1ef0eac3b7870506de04e4166833aa1eb07d428d50f3893a3e4a82ac0d920a943c61108586a1df08842c650c987664322032c04300ca00aa876c16f0086019404350eba01e4182874c5d90ec10596107810f02ca257a83ac21b20e9439e0cc837a9c4b389475947b78f6e1f3a872c10f0359438e1e190e18362437e3958784a1bb033407450dba13a0fb22acc6eb0ab143663778796a0f307b43cb46fd8be20a6209ec6eb20f104ee09e813b05aa1d4c37e50b1830242c286bc189031600aa86ac14b09f542c61c390b0a02f063480b4165a0b6))) (q (ReplayFast.packedGroup 6 0x28a28f7c08f0b820a228f6c509086501de1ec809100ee1bd28f5c0d308ed443e326910ea3cb15448f243278c860c9a2a6c54d21e147a604e80990579479624e91e4a3cf008400981c3017d47960c78518a23b087488e51e38d9e1b243148cc280db01b410251dfa3be47868f080df01c635628f0ccb301c233ca8efcecb1a2e03746c451dd81de1fd28edc2ed05d20742829c79d04de09ac5b2414784d2051c82951d98ad615bc5aa51d78bb202a42a98432a3ab17dc2d451d38d921d82407c6e7101d2e8601f8ba0a3a3027414d51cf81a23e8a8e6ca910c5a2a7a8e5c6e3226d438e2bb85751922133487151c98c1e0b524e2c5730aee15d44e289e50a46279a4bcc52512f1471e7ec8c709f1f186c25947f580763e3c12147b38f661fd28e2c33b079a200a8e1c1c71f4547061d180c2a37f01047bd51bda2a6090a8ddc1c90abd46e62ce85eaa36f027414c51b5896e10fc28051b38d52158a8d8c1ab017112ae26784aa80ff016c03f47c188c61f028d7c75d05a515860ce867b0ac142ce2e7829aa14713446454c5d84361b9c1e28fc720751c7e2b9857509b242cc62e4467a146119a24ac71f02c50fde24a83f70de9426e24280cd213546862bb857917be4054632519580a20fca8c5c5730aea14b429c8b1ca3131a245b8517f8dfe0fa28b9c5750af23f628b7c5730aea1a842b14c5da2d215cc0f881f90aea137462e50b38d4615723e0c0630b760ff23bac2150c271b8c83085059412196a194c60f0e3a16c41ea87c501de18cc31882090306184c16b82d50a6614141c3813f0f821f1c3b487750e620ca43ad90b2a2c30d547c350e3a2fe12b27d0cfa10f2132862b98575194142b622183eea09f167425950478aea15e421ac0a90bb210d27f4c5730aea19ec2b14fc58aee15d43834fb988b20fba7d2d0470c652c6e31d86cb0d860e8c35549178aee15d458b85251635044e7fd8112855f1b9c7e280cf0bde0aba487c5730aee15e47d28929121e120448b4fa58aee15e47d28485090e2c0a7d2c5730aee15e4599848316312e2e855868a96f315dc2ba80ed01e203bc5c58b790c4e12ca650c6a10ab9322e2bb857518ad12ae30d84aa98bb07342af4c5781fe12b25d4c60f01de0fb43c587950f221d7438e8ba8988f2e2c5bc870787c61c1a622c5750af230ee2e6842c98731e0461bc7f70cb530d633c819906f9258e1c4838712c530ce37086612159139e2df85ad09cd184e309866305ad30b6245847a985715ac29b862d0afe282432b4c2987324072613c0ef0c1e04547f482d6982716fc7c44c099f1e3ec2601c1a51f2d2ff633685148a0314045874bfb8d0e278a5fcc5cf0bd52fbe0d28f8f1f3d2fb62e684308fab08b43ea4beb8bb210ca045c08b03cd01de03b80b48177115406f80ba81eb024422480b6811b0f6c07a808d0de92fa63728fe6979b02442df8bcc97cb305c0d287ef0e363e5a5f1c32b04d12f362248420976b029c054837c8b2700dc0188cae84bb03dc16b825d1f3d000e001859304821cdc3d0875d1769000e16980030ea61cf411f4bbf80760d8c077828b0ea21e843a9873705ae164c7cf4bb585a60b442cc800b05152ea63ec82d70f8a1d0e1c386328c1716d43054283978e313c3a182828e8b0ecc1d891728e8716d401f84b521b63e7a141c283189d0a1616a825d8eba1cda0d8c1b10e6e090c2c9858f05aa1d1412e41b18e861d740d84283850a2f1c08c828317192e9685f8ba38e0a1df2141c283174613145d74ba385062ebc64684c91932072c1d983b10d460e925cfc20d21c50a0e8ac8283173e45645f280ef0b6a00fc3ce8ba317d20c045fd860f174a090c1358be2974b0ecc1d8873f0e7a1c6c3ec811722de18ca5d1c79d076a0c7c52b428398422e8c3ce83b3076e298c52382cf050616d401f83d5045e093412a8fb897470ed452b4b5d8b6a00fc5ae4ba187de1e543a08f9e96f703dc5bd4b998b6a00fc7cf4b7b8c2a126a142cc3f050a2e325b8c4410b7e1792142cbc70232313c610803f0b6a3e7c39d87dd0e6e1d743d08b7b050a2e7c8c291ab23122ea45da85bd08821782142c36316e20a1c14285991727002c16b4b7196e21e725c4c5cd0bd52dee01f85b51f3e1cdc3ae87a10f3a03bc5bd836305ae16645c0c28716fb0a846064b7ba2b22fca5b8c2a117412d767cf8441156b1cfc3c983ee95671e1c3fe47df8fb21f7a152c75d0eed0a8e3ce83a705460a947f349b18dca0f123fdc38914d11d6e117809300be0032165c3b3076a0ec45598ab5071226c20d8c25d0b2e0b5208cc119178e1d6c17b81b122ce0bc417587fb059630a45d18c2d184e00f4264904f182d0b2e3fd82f10eb60be417b81b122ce0b2c5c08c3922b22ff45f642cb96ba2dc45d29159173e0b2c5d04b5d8d8a177436686a916ba2e341d8915916f62fac5f18685077629e25bdc0f10c1a132401e879d076e0ec45ba8bff05422dec8b08a4296f70ed41db8a3e96eb0b2c6064b5d971230ec8ac8c0905962fba3fdc2eb05e20be45cc8c47186e45645fd82cb18291d6e3ad8b9305d630d41788c4522b22fe41658c128eb73f6c3ad82eb16f51fce3a1825e8eb70bc45be916316ea2ddc165c79d076e0ec43f941b182321e741db83b1036216c42d58bbf18ae0bc41759163180630e461487f317d906c608c81b10b5a) (q (ReplayFast.packedGroup 6 0x26620b2c6c107963f5410385f303d615ac2fa8165035a0e441cf8a69149a2a3c52e83ab0302032c242813f200649a20d6c6cf25460cec1cf82dd110e330a0b2c6e30d820f2c7ea8207070207ac2fa853f20c21f3c3e587f70ede05940d781b310be06b20d9c6e3242d06b6527885b0bd9059636792a306760b3486e839110c60b74661415f8d82412c0af85f5035a497410a83410dc615ac2fa85f306b206bc0b288ed11de23c447b895f075e04fc0c080cf0e5d05962fa81af0be6085437186c90d8206cc31a88771986496c31c839f0d5605942a7906121d61f3c3e5887512a61ea493a41af8d820e440d78a8983d20f3a4afcc3711dd21de37182150a7e41843e7895313e20e1c43b4953858a30dc51f4877909a27c442885ec90eb27b403c92288c6b21641628852836747dc42b41af8be21b241bd837d04760b8414c8025198506b62fa92aa82cb1b24360851f0a7a1aac31a886f10d6330a0afc6c120961b040b28fd50796081c1c0815f120225645498a9f135617cc0878a8d090a0e44819415f8d8205941e583811faa081c0af8957152226a40878391073e299455081810cc61b748e68545035d057e360816507960e04371815f1196208c4138953125a257c1c8839f129617b44ad415f8d820f2c1c083b902be268c8b68391135a266c316911082bf1b8c36083cb07023f540f582070d9e06b429c810f12be40d495087cf0f9a077c0c0834d0e421c9c0af81b301ba23bc92388f0835b0e0447c887510ee17cc1c8839f1512298c54a8485247d05961a085f524be497493086e3041e4aac933853912be043c0b2905d0f9a077c09f8727035a03741ac88eea4cf499c52352ab928e24ea954d05b20c14a9e2a48588a223198c88852a5831a0e5c16c837aa54708dc11d83388cb3282432c52a1841241843e787cd0e421c9c91ed23d02c1445686e83870302445294fc3ff25054a76170837aa537063461452999e123bec22d8d68a52f1b24367849f0c7218a2870d0e107814a561f183df09e94a4e0aa833f1f264a4611d83e30c4e16a2947c825105216a2441c881110616a2946c87110e616a243fc87d10fe16a2945c35b21294a2616e833aa50f0b7484a505d842a043c82e895ea28b0b3431446b1893e401232ecdd7228a34c232cc65d0d621962942c6410cb54a0e24f84f4a50316a493fc49f1f2549f6112858ca4f717d48cb527981b6081246bc20f11ad43ae2bd90eaa4ef1b047f95261a4c227fa93ac9f713ea432c4fe5273858a23d2935c5350a6e2a1a92ed25d1315499e47c82c513f1496e92d8a02a1d7499c9354fb581420a62556c51d03e613f2396cfb5227106be345872d035d2aae556862d15551c8e0a087228d1b43ac346521d86a64872938c13f06b2296a84fc6df213d49b693689f4a4df0d644a4526d93fe12044fb50898aa64222935c8f711ea120447f52698dc6160a933c485090e29ea819ca9314ce14e40c090330af9089e113858ca32f465c93388f3058623b2933c8d9232f465c16482c5148549960aa833ea4c70e7486351f18af6121c8f8526191fe0b14524494791960b144a3525f940224041628a4aa4bb23541628996a4b7240c1628a4c9fe70d747f946f38d4a1bca7b4c0791ed1496610a821111cd495e36f853720c149567da8162a4a714fc1c4921ea4a30b64614524f83e60cfa193c13f064d41ce37390730f111dae37182150ed54936321834d0cb5492e54a853b14f949267c181629e033c046b58d6308823592689cd131a2a110c65b524785b20cea689c4411a25491637181631f06195a921c1550679469e01f82428fe71fcc39b4f77807e469a073cf7701cd076610683890ffd06d63df877e836706cc0ec81b4a48311fc3cb4647859a191a91fc5ed216d48f60ef81aea0970e748254e21816627d270bc06f04d1350670b8d410886388291dc19906fd48e60398266a46f33241398de2a46b084c61c52338c8630aa61ccc39078134fe0708d3ea4631b74321813f1fcd48be1978204a45b1b8c10a8582a2f3003c8bc474d88821fe212fc74d04bd48ae1128796a453251c5248f69147d1c8e1098722a43b084c90e5227869a0d544f7522589121e5a911c21b243948864f78a01069a24ea90fd03b1f8e1e2290ec6e721861e2290dc1cb0185486608184b2a42b48542c152178c86196a90ac7cf186f190c61b521385da0732908ca090b05483e0c6837aa41b27cc501838513e1482e9058e11089234e2905c45b088234ea904c09d0181481e5438a61070a29aa7a6cf3f1e9a110c6cc520580820302901c60f01de0b5a900c0ef239147fe46a88f1070e240a12ec61504b9302601b8c08982710ec6094ddf8b5a377a8c4c5ad231146c604791b097df00dc5f74c2b8dba30aa5f2c5ab17c902ee01680ba89cf110427351118dbe4442896c35b225947f68fb8818974316d45d051fb806e090a856c0392159300e01a8c029f7300e47dc4b718b5a2dc28b6c39f22d9432e06790caa173085c85c5069842241a22bfc56b0afd47e62da91f8a317150c8c54c2d8be630b22c9c03f0b2543761c390dca17f083485f50b7841e42da405c67710151ebe1ea87ae8f131b9c3c45151808a031a26bc4d722a1406e376901aa3f300fc1f5483f870a0e2441f51f7858a213a8fac8650586213a8f9c5b5098a2e828f8ca23090a) (ReplayFast.packedGroup 6 0x34966928262a583167c2f54feb9fd63e7a95fc3e3094240fa95bc5f51efe4adc15d522fa45e3dfa06ac2bb057a035413452bd803203441348f7ea577179c95c84308c3f188c30f86d8a573034415e52b781a20a6a95ac6190c2e1b6287bc2170dca43dc1e24a55917a22ec03a807914aa2622959c121026240fa828cb57070a2b62618c0cf20a130be6188c2f04094ac62f7824d100941ee10b907aa55f15542c252ad87fe3f2c941c1fb08f5430e10b8079059241ee83d80ea9f1f0d4c82f4f8d804610ca39cc5b10f8a183c7d24125a002073a08dc12502360edc81f82050316429a312c625005640fc03482be88cb13a47c784e08787085c1e142b18bde119439c82b082e705240b94db99f1a04426dacdb91d6e3b8c2648db48f57086c86147598d921af430347398f561d6203dc0dd0e7201ea380c22d04de016c380823ea48f07b47bf4eeb81e203bc775498d870a26320d5c1a7035636ba508c3df0b5126fe4c78a21070e28424dcc9b9137d490e26490da982f16ac60b4be5806a2f920edc52103b547ee0e492469c33177470c4aff8dc62bfa193c34d064d06be33c81aea11319249414f798b5e47ea397c64b0e5d208e33988229cb719b484446b18c921ac2572c64d24852b060f78f7880ef00b403b43f787ae0fda09dc13f02752ade72d8ac1156e2b92560c34306a22b0255bc34b156d49ce2fa908c9b1b36346c2cd85089a115421d8d7292ef49cc956897715c94ab61a8835512cd35ae6b58efd9dfa113422a8d629dfb359c22d8ef89ad73c1477e844f1ad54aae7d383e692ef0d3c4bb52a1889610e4758529f8a1a066a3a4c7490f0148a62e8842c9e5329ac914899e9b0b361421e844f1e5136166bd84371b094a36796928988b23622811c16b04093aee6c48f4108863cb26e6d0230aa637326bfc43f1afd34f6298853d169934ee69e84371a7536e675d8db9098636c275dc4c7098a3aea506c34714194a1e175833ea4f713344b04da79b4e397293bc9f314020d1c4f74e5b945628641a38a0a9a3727cc49d83531401344672d8d111a3549d622a843b1b0148469088a7497b7025c5ed47398e7208fa86dcb990b6a00fc86d525da4ba0d7a939c94114560d4c50c526986a20d2c528526784f2333a930c0f1097e25aa84ecb99213a47e292fc31b24bb0cac18c4d159a1210dc2268d149caf10dc72b4fc19f8216cc2da8ebaa4b7183c31952499d6a3b7c2648db2a48f01242688dcca47f1834319523d8f3e108291acccf198a09b4675522599e638fc1378dfaa1bb1b2436086a90c6e330a72ccd171c4609bc72c46fd86be0ba493242b5856a1bf27e9c03d09923f4a313c62721b938662d68e1894d310ec2268eb0926b24d45344f01868e3c02547c527161d24de912893694d32a3c534522987062982912c353125d3dde2da8f76a187430c82f52178436484e37385831f8e41da908c9a914cb0e0c5324adb87be0f7420c4935951e084c106893493732b6c1c2838913712b6e56d838313d526d608484e4926f26d41a28936a41f445c2b147898f0e1e2254ac193152947de1129224a3e3128c2b34eff88863bfa8e5c6e32422472a8e6c54f0d4d3dce10c8f72a32718b429b900e9ee702cc29e8f72a26f05049249136a0ff151483f4fa98dba3ea28b6c63706312bfe3728afea223123c2c250f7956644da875c21924d1039e073858090231b8c40850e787fe443a86ec1090961141637186410a0a1caa865d0df15a1254e16c895306f540d61708310a067190c1a38c36a0071b3c94f91d49f571a241c74f579faa07ac19e4aad8d921b3c556492f92660d1c4974aff8dba2bfa346c53f0d193c560c6921306f52b4637283c0937f26fc568838715fd373607f81369adf18ec3554cd99ade3c542218f0c9873110c6e64a95952a147261bc6e518712a5628d84a50acd2a4e3729234951f086c1078215126529a64b48209137d23b630e88ec94ab047c0ba4a4f8a8e14cc58e4a4d8ba210c2504c6d70daa256e04d80990409238e8f8895b11c5257e36b86d510b63ed47d5495b890223824a9c1f3067523b694884e490ef008409b487587223fda152c3530549218e09c833e90bf149c0c18f5690b7174c14b483ba326196a413c04b1ef5208e1cb82e1241d05961a68164902349a432085048fff388c1358e588f53432c3d5878482bf057c93d476f8d4217aa397c35b250d1cae10c84850b05057e93b815e8c6b09dc66c45eda4e629121e9c1eb0b19057e2fa815f232d0ce65378a47058e23e2152c10f04260e242a287ff0f021e14390872b2479057e113815e840f0a941c741af85c2439a0d6c33b067205441334165842a49a450481b282bf17d48cb85f524be17d493085f50d821b8c0af8fd50796081c10f838102ca232c4118827125a17cc0d7839f12a2252c4ad84850bda160a0b2c15f0d820f2c1c08fd5043e081c371856b0bea1b3c0b288ed11aa17cc1d781af073e23dc4788903019e0604331853f20c23d5c3e5813f21ee23ba0b2c15f0d820f2c1c08fd5043e07ac10385f50be605941a681ad1332216c42f8a55035e0e7c2428a4f0c6a29720d6c5f30be20e0436792a3067606b41c882dd251a330c24283d3102220ec43186358bda49a20b2c6c11faa081c10f85f303d61b3c0b2883b10722684661848524d21f3c3fb81b32512)))) (q (q (ReplayFast.packedGroup 6 0x11fc20c856f1666100c0a78b2d130e326c09b85710ad60794023847f083215bc5998403029e2cb49678c8f116622c40a984a70b5213c427984a90ad2249c27a8174826f15c42b588b3008e11fc20c88b10ade2ccc0f28153094e16a427884f31936100c0a786710ad204dc00881970a3610ac5a08dcd1cb6275480d8aef0a2a0bb417f902b185229945af45158ad205ec27ac1ef0cd510ae2b8856b12fa2cb209bc5710ad622cc023847f083222c42b78b3303ca054c2548c9b0806053c596802b025604c409b41538ae215ac64d81e5008e11fc20c856f1666100c0a78b2d116222cc3388ba70a2a14740cb819300562cfc3168b410256249a0a7c56b0ae222c445986710ade2ccc24e84df09ca47942a7814f0a3a2a540cb81350055053e2b8856b0a9e2d0428f814f026a15c42b588b3116244ba0a7c56b0ae222c445986710ade2ccc8f289d5021a12740ee842b0b524b6431482cd05c2445456940478ae215ac45988b10ade2ccc0f28047029e12742728043081e1ec20a7cc9b03ca011c2b8856b116622c42b78b330ad22cb42078a9702a613dc27a8ba703e607ac0fe814f25b21474215806482a715bc2b58571166607942548b2d1936011c0a9808500864b3c4f28c8e82a707942b8856b165a2a5c2b78b33094e22cc45888af03e6054c51b851b085616a254bc5710ad622cc4588670946f15bc2b5857116662cb4457814b1936079402384a913cb14244938987968225f63168b3e924f079464d85710ad6154c09bc137160d22be64d81e5008e15bc2b58571166622cc45884fb0d7e1b1c36792d9167e18b45a08b07115e14242a985e91b0a3dec2ed48af8ae215ac0f28c9b167e18b45a0856f1666129c45988b120861a9a023c5710ad622cc458856f1666102c02383f30f631274844913109ee1b1c0f981530b5210ac28e4729a3aa11d421385a88e4f07cc0fd91d30a3919268a384f884c707d4237851c83cb15c42b6856f0ad611fc13181e516a22ce496584ad89ee13d40fd86cf08f507960f284ad099715bc2b68b530dde11fc26544ad88fe098c25684f903d64362256c1e508fe3f9435f86cf0b0a422c3cb851f03da0894324876109591926131847f0d7e1e5c0f584f707be1924367849f0b9a181a256c5710ada078c0ee86b315da274c48c8b0512fa2cec59e835307120f068a490df0781127e7c685a883cb11fc7f2826319362abc2ac86eb0f2e089424f8f9317c20ffc2b8856d15da2cac4e9897d158a2cec087834503c9127e2b6856f152d098e2b8856d0ade11fc131849f16621c9c5a98aaf0ab21bac5a284ad13ca47dc009802101fe249c4c380bf162e043c0598b728e4f11fc131849f0dde132e7f2856f0ada2bec2b88b310b0a422c8fb851f124e27944c3838909961c9c3bf9069146d132e2b6856f03c6452458b449f88fe098c64d8c4d07fe127c5c2856d0ae211fc64d8263189a0ffc24f8b2b115e13c424883e30ad2078c0ee85590dd633c44e985850f2e147c48c81ef044a2c1436c897d016648a408790e5155a1ca43d884ca893f11fc64d8263189a0ffc2b8856d093e2cf4557c6eb255d127e2b8847f1936098c62683ff0ada2c142b8847f1936098c62683ff0ada155c4e98fe515da0e242c6891903da127c45784f107c6078c35980b30a8e2e7c3778cc3058e2b048328aae989b2f842c685571fca15c42b681e303ba07ac0f6822509f61afc3678585255e11ec28f8b3d160a2bb459d897d13a624641c48353219645225f0cfe50ae215b45f081eb03da089411084fb0d9e11ec5958aed167625f44e9883b821e20ea5f0c7970d7e1b0437584fb25062e162b8856d170a2caa5e9c56d0ad615c42f98b3884c715ac2b688bf0ae22ce42b78b5107c611fc965910f22362b345588c4d169a1284801847508f6028c06b84330056098c58e85cd07e228ec1268bd3089a2f82626c47f193612d496585710ada15ac59c856f16a217cc616847503f6028c2198b591f9617542e6862d0d7e2d6c81486a90746157a5d6c39f079d2e9e5d38c4d09922eb25d3c4bd174d43d623a84770d9e425e0fd84fc98e711d423b86c918d307d428e4ba789822e9a609c47508ee1b2487a45178a2a145c36491049757304c7d8497f8332425a09bc56b0ae2275425a897f155a043c6248ba7087a04dc0248b828ec715c42b78762970b15c42b692d2955b112c25e844f086e13246398b85175647ec6344675955a11d2338c6710cea16a296fc5f30ec13e162d984b90d0e48fa35cc56f0ad61ae457e8f850682401a7c2c56f0ad63e14494807914711ae635c81dd0d6615bc2b583530cb63e143fe8787078a038c494483b86a6079635c81dd03ca1acc41d476396522cd43168b36892f017424b876307f53e1635c81dd03ca1acc7c252dd8d9e11b427e52db802a009c09b4877802221da96cc6490b514b5e3748606a5ab2c2c3168b08a5a72cec3168b3ca5a3035c01552cf898e2ec2966c5cd0b5110962b8856d012e171c21252cb8ae215b42b7856b16a20ffc59c52c988aa2e3a961c0492585125e2b6856f0c1a125a963c09f0055026604c809f0ec14b163778584a587071c83742d58c2a0b528d7c6ed07950ac61b182a1202108fe25b8ba0819f033c158400384da0c7c11f80030e6e16648d75073843641ca8b0c21100f245825f5c0a917d5) (q (ReplayFast.packedGroup 6 0x208c82884fd100e1e1c5688353068e26243978aca84c711d4131876088db1bbc09b4153826e011c30d86c10d7e11fc0a7c3ff212e11ea09bc04708fe129c26581370c36185c0a9814f0e4e13e20a7c0470ad22f4c0a74153808e04dc30d84cb0ad211fc0a7846d095904de23f84cb02a6128c25381370ad215ac24b88b9093a11c2251c3e307c20f7c33a4497a3aa1ca433885a9084e1d8410084a30db1054e0a984cb094e04dc023856d0ad611fc5a684cf08e30ffc25641538996129c023856d0ad215ac23f8153117e11c424b846d029e0d147c044978996011c23f84970c3612b224bc47f0ada129c2b58153117e132c09b8b4d08e2011c25684d3068a0f0458e4471894e15ac2b68153117e2304265804708fe11c487a84750c364752238c3ff0995054e26584a7026e011c2b5847f02a6145c609861b093a13c445c8471092e1d82238c5f71421054e26584a7026e011c2b4856b02a607d4100847108de4ad424b86c70a32127445c84f482a7132c23f85150d92054a28ac569008e132c314842707c216a425381370ad6145445c46298c3614640f981f725ba4ad228ac4cb093a14640f992dd099611fc0a944cb883e129e23f9099094e14542a48aaf0995145623f80470be615bc09b84a70ada2d1484c854b0ad218f428a92b4826f11fc09b85850c52011c23f86a11f0118a602384b50c7a185c30c813708fe17cc2b486d90a2b07bc3cb4511833225fc25785108a270664288c67906f504de2b581370ade2a6227ec68b0a822c6220fc56f0ad62a620f2c389083d04de2b5856d03ca04dc25383ff01b22ac410081ed03ea15a48878d25159a2f741268a3a894f07940f6924088e7113c5ca413783ca11cc24b84a708fe128c23a8509084e011c2b58137096a12a227ac3e108fe1ca2254cc8f0896114c6289041171d129e239847f03ca125c25684a38d8e13c41314497840207ec2b4847f0db20ffc27e851108e911ce0f281fb0d9e11cc27d442b8b4a18f21e0c3c118aa113464f441f8a8a43ec83f43c18896114462c434587c24b320f2c47f0be6054e1ff847a829f4ad430d861703fa13e209bc3e10c3614242d485851145014620f8c75086e3162023c137008e11fc215879703da01441ff8c2c826f011c0f2847f085616142a4854b0a3e422c7f2857103c61acc09b8ae9165e273c48a8b01071202cc5cf82c9145d04de023847f08561e5c11281e50b0a152c28f908b00a23f9464d8571026e443c0a792d502a62bcc5a189d91076260a0a9c57103c60774359862d15e2275c4c08ac707120d141e0413799360794023847f0856161409b879703de07a42a580510ae215a41ef84970ce2147425384f102a5125e45a862d116d054e66186d8826f14240a99063026d107e21d844d1891053e48f862d1239019636086bf2559014602386ef08fe011c0f28c9b0b0a152c2a48763008e079423f85850a9201942b78b49008e11fc3cb81ed03ca326c028815325bd0146028840908ed019602381e5193615c42b7847f00ca053c316842b0b0a1e5c2a581ed166e107c3b0442b8dde011a20fc05102a50fee1fd8b28829f011c0f2847f029e0fee2a492c4829f0794023847f0ade2c34377856f1fca2bd40f181dd0d66161484587970a3e152c49089db044a2d2c059898507120d4c8704065808e079464d847f0d8216142a585490be61d8a023c1e5193611fc02383fb00ca054c96f814f008e034c2b7856b08560ffc45d841f07c6100407f802b025626248ec804708560ffc0f686b8829f11fc0f28047083e0f8c0a7806508560fec2078b6d01c64922215c47f008e326c0f283fb00ca054c212c5f308e9107e64d81e507f601940a9804708fe31cc23f8c9b03ca0fec0328153008e15bc2b583df07fe22ec338826325bd01961fd804703ca15bc2b5847f00ca107c1ef83ff080222ec5a3867109be1394131851f0a9e15440868b5713ce10942148135225d10962b7856b117607744bf876115b21b3c8ea91452229107e032804703ca15bc2b5847f095a2d1c20f842923d5107e23f804707f6106425684e5185a010c2b7856b117622f406b811f010d01961fd804703ca15a42b7856b08fe0f8c20f8419084a22ec5a384a50946475423a847b0852144c28481ed04020194274441f87c60fec02381e50ade15ac23f83ff080222ec5a384a323aa16a4213876103da07ec069814f1632103c51c8a5516d210dc5b343fb808e07942b7856b08fe0f741fd841f08560ffc20088bb168e129425183f10056475421480d30ec110ae1ee856f0ad6109445d8b47094a128c1f884cd23aa304c23d842925a11096253849d11721ca220fc3fb193615c42b7841508122db4642849718c50fee64d81e5008e014423f840908ea17cc023414f8ade15ac40f892907fe129c3944051896a0fcc02892cf191e142409bcbb109823212023c137081215c42b581e50ade2ccc45888b3008e053c2b686710856129c2d485bd18c62db4637805d07f61e6c3d1841f084a10ec5fa85cf192910ae28e81f3081213da0a7c1370ae215ac45988b10ade2ccc0f2814f165a0fc420487b08327064c015414f826e12d482080470ae215ac48d8b6d01be2e3a09bc0470ade15ac2b88b3303ca326c23f84190806053c596813702a7314425e84c3190a142464741378ae215ac64d81e5008e) (ReplayFast.packedGroup 6 0x3bc2cd86f504b6472207fc7410f3a08bc5b083a71f622f1c17b8c210c1e166c2dd85b90b6e31842078b6b00b6003407b81850c6218cc36e867d0d0642a435d405180a203fc64187f308b6110422b8b8d18da3234024895c80a317042d68b610f3a0e9c5d7805108b61ebc5d0875b178e1efc6104051975e17042d683e507aa2d843ce83a7171a0a0c08c804b1842183c077875b1f36110422b846918da320c02887170f8a06748374051845e1d743d6859b05aa0b5c5bd91550b7616e41b6909300a219123adc0ef0c1e00f41ea822f0f161e543c8875d0b361c743ad87d923920b5c2db87c5022a18c4319818106da082491844698c1e012c2e085ad07aa1e74117844d0882115c63d8c6d191a027c284842f08d231842dd859b0e2e467c3e240ff81fe1e6422d844108ae2e346368c8d0a1213448ba859d09611e665d08bc70b5a1e643ce47f397422f1c2d6879d0fe61e6640f83ef181a0a843cc87a10fb6201a40fc78f0fba201e2e08fef061230fa3f9cba1178e1efc61080f70922183c2e0862b0b5a0f941ea879d045e0edc1d88baf09ca00f47cd878b0f2a1e443ae859b0e3a1f6416a85b90f8a045460b8631247e095c18f8209186e2aaa3dfc5c10b5a0f941ea879d045e0bdc8b38119175e320c01c808f0f5e03c4306878b0dea1e842cd825923dd1ed625e84c31906142464647b18aee43323d1c4e923da13923cdc4d907e51d8e7308e7d06c63a32398c3ad027e1cc2394c79d16c609cc5dd472783de07f40ba46f38dc2060c2998b9e8d73192c16e833e8d6b1bcc7fb46b38de20f2a340c673253919d62438f728c930b241a8905e8c5309b41378cea8c33499c71b42d38c1e0d8c16945f78b5e2eaa2a6c54d1b3235f42268d8e8b2b20c4417802a8b23114c2288d7a8b1f03dc16a45878b0e384c70e4587887a113c708454d8a9a113c22d8f588a9b3cfc22a8f328a2f173421941e58586079228ac5151ac6359c21b8d648a2b145477c843d1ded14562278efe885710ac18944fd869a2ae43168abc878311341e044f5950e0e1453044cb9df63c1c25f8dc0895b3f7422a844d1aed12a625492751e8211246c444a99ea6364c21e8f48832f118c0cb44a3a21e48e45724497876e1bbc2fa86d88717435c0e643578dc21b741ab40b5871e02d41c58681042e3f9a239c79d045e0edc1d888671486095437a441f81ba02da1fdc035034a02e21e9c5af1f123de21e0c3e5101a113c2258d9684c7375c79c84bf1eb9097e109821711a107961a1824d1c6d078e2e085e4835706ac69481a91aa107764e18b150a7e2c42027c04f018d053e150814e832f10dc91e91f882a716cc8de923e829f023c0a785910b1e097c144414f8486053c39b85950f420a220a7c7f3048504de29f820f201d01463df87b4808f11cc023847f00a2053c09b84fd0b0e07a4265861b09a618f209bc47f08e6053c2a684fd008e3f9409b86b50ae2078c0ee86b30ade15240cb8aeb13a207940a982250951065e023805108e6053c2a483f3002204dc23f81970f2e12a435f86bd0b3a186c2188648832f01440238473029e15241f98015002245a423f854d09fa0f747f281370c561ad42b881e303ba1acc0f48225032e107c1e041978ce22fb428e861b231d053e0238051026e15c42b683d322d22c140a786a1083d053e02383d308fe1acc0ee81e30ada15c435a813708e63f94576862b029d014623f84731fca04dc023862b0d6a15c42b681e303ba1acc1318aed07a601440a7cb3d029e1632028c137008e15c42b686a1160a01447ec8196829f08844e989190a3e0e240a780b316090f4e23f92c508e5079623f847309fa3f9409b80470c561ad42b881e303ba1acc2b78aeb166e25ec0f283fa84c711fc239854d09fa3f9409b80470d6a15c40f181dd0d6615bc13186190c360f4c57589d102a6152424b4153966e2ca4315854503ca0e244bd8b350e5e054c1a38ac287a7011c30b861b08e60f4c27c43c1895a2702131c47f08e613f47f28137008e18ac35a857103c60774359856f0952089411084a304c622b445b88431066224c24e81e51155098e23f856f0ae2011c09b847309460f8c25481e909fa13d42a4849d04c60f0458144fd8dd6152c2c244f58c7a011a256cadd161625bc0f28b00894712a40f484ad0946132e28c86bd0b0912b62a58f7c89531e5c2c386990947152431e4473826e15c42b58a8a832f128c2398c588327065c0c944a780824b1a251c455089a2e0a238c14b08db08740ba441fa5923252131c671068a146a0a7d1030d1504de253847f026e1afc20f929508e211b40a786c10d7a011c0ee856b0de2128c24e91e521e6445c13181f3084e2aec2d4823b118a225c446837f107e40ca253c47f026e1afc20f929508e211b40a786c10d7a011c2b586e90946231c24e85a9084e098a251c6e90c79107e236841e88e304dc377847f026e15b42b5856f00ca2d420a7c1370dde053a0a9c68b21562b420a7c56b02a615b423f81370d7e1b04023861b0ade053c5a84153808e186c09b86c10d7a11fc131815308e212a425181370d7a011c30d81530a3207cc35f856f0ad613e458c44a3826e11fc35e80470c36054c24bc51903d2161a238c639008d054e0238639026e011c34c86b503ba1acc2b7856b02a611b42b38b57168e18ac3788b5515fa))) (q (q (ReplayFast.packedGroup 6 0x7bc0fb8c3f039a06941b1899a816b01845d78009015a000c1f281fd076608040f781f7076a0ec417c916705d60bc464c84e5206e30bc0bb8c3f039a27840d2919d125d01860058c930006458c5f98309187e07f410081ef03ee0c0c006cb75185d00260018fdb1719000e5e3800b1926000c01f8009001a30841868baf01de458c5f9879d03fa08040f781f7181a09ac15081b1063e0c04617400380122f1c0068c21007e16d40058c9307660edc61f8003016a3e7c39f870f01722fcc8c185cf053a31b40448c0d088602dc070806081733e7c39b875d0f42023c1b1828b04ba3ffc2cc8c8318da0b5c30d84cf0a1203b42584003978e00346108c3f0016324c004803f07ca1e740fe820103de07dc1db8b8d0506405c5f9836300060c1c61740b5991a2f1c004803f0b6a1b340fb84591f3e08fc8f9873f19062ebc38784d72362146c8c28bf280132f1c0068c21007e16d40058c9316c21e741d38c990c1e04640048c3f06260c643e487370e7a1e843ae87d90ef202d433d862f0172458c5f940b98c1e0d8c169900b20220b5c1c7838d06420c8c2e185c5054e03cc0d18be8816b00fc3e4873f0f261cdc3d0800d184216d43ce80b5215a31b48c2811517e502d601f87c90e7e1c3c0058c9307660edc25a80b517e6460c2e7829d18da02246068443017202dc0ce80dd10ee05bc5b540b5896a16d401f87c90e7e1e4c0c38c8d0e7a1de438787370eba1e840068c210c1e2d843ce83a7011e0d8c169900b20223ffc16b83210646170c2e282a718da03cc05a87b51f7500260068c21193200fc2da800b19261e740fe820103de07dc8b18bf31f3e1cdc3ae80ff09922ebc17f8c2f063e09b48e48c0d0012053a0c3c4c31f7104665e3803f0b6a002c64983e5171a0a0c08c8c3f0e8a4b0c17f8c8d18da182c261843f156904660058c93076e405c5f9800d1842183c01f85b50f920d8c39b873d04ba1e843ec8c831ffe31b42e68fcf22ea1ed48c88c8c822b0ac4606400da2ce320c0068c99097a0f9408c80ff8016324c5d0844f00c3180c63d405f985e05dc401405186a613f2006d16719060f9408c85b50c560bec5d7836f097e0bd45f78c3e80170f940058c99001a308417c916702320bec5e38c8308b62ebc25f8ba0801b002c64c800d17e601443a8875300be2f1c1858c3f06c61e740fe820103de07dc1878305175e30bc077831f05a1017e02887a10e6e2e62028c00d17e6002c64c8051178e017c1858c3e80bf17043ce83631701014602880ad001a2fcc2d683e5047a00fc1418f9f0e7a1de402f819d038e072461f8c8d06c63eaa02fc00d17e616b401f8f9f0e761f7402880ad07ca08f414180490016326402f8b7120de31b202fc30d187e0d8c344825d1ffe32346418c6d0a12135a028c00d17e62e340288bc708b617042d68f891f6101465c6803908b600345f9800b193201441858c3f034a0c3c5d740518f3a457c38487a116fa47ba006c00b193216b41d981ef03ee0edc8c18c6d0882003461f806100a245645c6805f0399018601c9159171901460068c3f076e0ecc8c18c6d0882002c64c85ad00a245645c6805f80be0c3c5e3405f812216fc7d890850e6e1cfc3af870f084602e427f838709ae09746414051801a30fc1db83b3230631b45d780ef22b211042df8b8d0122069405c87090e1a1c443af8f8b0fc6108c08b8b71231213fc25a867b0aca3232006c3b70766460c6368441001632642d683d50f3a08bc1da9159171a00e40488051175e03bc00680ff0d4632340d384c5135e26cc856825520d500360058c99076e0ecc8c18c6d0f3a45645c68051175e00342208b6103fa08041d381ef03ee06741808c2f063e045418f80ef012200e422085bf0b5a0f5411780b90e121c34388875d0ebe166c37a8f8b0eda1f8c1688423179a1994308806100be093c0888b71030e17bc0ad83571fcd00361db83b3230601445d780ef22b22e3463684410f3a003412d8259022900361db83b3230631b40488039088216b41ea879d045e00343ca83ea822b0ed41db8aa681ff0ecc1d883a480a3002c1868c98801716b41ea879d045e2d841d983a7076e014425e8c8322ce308430780ff178e00fc0058bf3230645646368b8d0b7e110404885f71f62421439b873f0cfa19fc3af859b0e1e2f342dd85b90b6e02dc06684668017045461f80ff178e00fc02884c9175e12f46419167184216b43ce85c11f3e1cdc3d0875d03c647240058b7d0511078e3ce81fd040207bc0fb831f05fe30ba08ac0ff178e00fc02884bd1906459c610860f0c5616b42ee83d50f3a08bc36683b30d8a0edc1c08685048e1aa439b873b0eba1f745b88c6d230a2fcc2e0836305a6166c12b8aa881ff014425e8c8322ce30842648baf0986323431585dd0f3a07f436682010d8a07bc0fb83090d5230fc07f8b8d22b207245f9830306c630bc18f82ca81ff01442648baf097a320c1848c3f0d0a459c61085ad08b603fc636918517e6078c3a5915c81ff01442648baf061230fc01c845b0d0a16fc6ef40518b5a0f541d983b700a22fcc8c18c6d0b7e11048ac8b8d00721ebc048878b0f2a1e443af871d0fb2108c5e680ff175e1eb42df879d045e2d841d381851842459c641860d01e2126491f850307ee166c31881150c82450433f85b70f7106163ae822f0c1e) (ReplayFast.packedGroup 6 0xd64012859f0bea1acc803839103da17222d1d2631079066e111900681ff0cc413440bf90d202fc0cd881b033a009400b80bd0a3e03fc059886e81ff214c81e847d10e60334443820b0b46167c2f7822710fe121436f80e700f209cc13b88291a6a03fc2d345ef88fa21cc44385a30b3e4464113887e8337067443480bf004a167c0cd90070d6607b41ca829b20c9066e37680250b3e0f841f185ef079e0e5434a829b033631a483245ef8bea0edc0f681f10bde3dfc36c83310b4d17160f483cc8b870e7c8d740bf90d2170c05f43a1843e0e8476845c39fea00942cf83dd002e0f8406085eb0b8902fe4348025002e02fc2e145ef804a167c364866f0b930a6c15e45c38b924b042f786ed003e170c0cd83950b721acc8628be3248d066e014801f004a167c95b829b033609a483281ed040607ec7ea8331056d170e012859f0cde1a4c14d85c3218917be1f083e317f917261ee83e10b8b202443745c383da41922dcc6ed072a2a2480e447d8bf60f7c1f080d908f916de0f981eb03a112f67ad8f37097a3d8a2c4c3df07c614d60a584f68a1f1bbc8884503843a049c0e844ff8c820d4c27687b30cad13f610f839d03a1135e68d82ca89433cc4885449b843a448a239d20b1a8111ae4ce82c911a911a62a289c888cf0e148c944238d361a4436c440ba41e159a203c6f11fe50fde30f84b087931bbc83343a78a4614f429a89dc871b14ec29a8a3486df17242e586d8830b061494684531aed0d5e09f834d22710c8e92988d28637256c93c430f8c360c620d8c1b1079d0c36326929285ab34fc71140ff86b603fc11186bf1fa90b4e80685a90b9e0af2165c9ff13e6262c9298a028563072487842a3889a10ec708429da21629342f382ba852f385471384bf1b3d0a2608e817684b7087408d817684b307b40bb4257a216179a12ac4a109c9093e1508d4a848f113c01c83ea848b159c2b182438a12139211fd1350acd053e2e7814e83fb120c57741f78b6246320f1c3df250106c60f682be834f0e7480941a39e0611347844187a3d203020adc9f514d60b2447a415982b605620c2c44b2511056e21b84431b1105667a0844f1b01054e1b18b930515053e859829701420afa08cc5b50df5045613a8f7681ff0d64111912d079103ce0a09255228102e61aa81410e5a450205ac5f3080902560a48e1680c7193493240618baa143c219405f97d641542174051814611ac217400d84d2099403582bc8017116c776845508223bba004c13f23360c9a001c79d03fa08040f781f7001230848b38c83000632340058c3f001a2ebc17b82ed05f62f1c6178c9904da3e142d987f10e820902006c00b187e000c64680091842459c64186cd0d8a07bc0fb810d035212ec0e8800d178e0be464c86ab09c62fea006c0091842459c6418003191a12ec0058c3f035203c43ce81fd040207bc0fb803b022e3e2c38d873d0fde3e1464c82ef185e09b48a5400b83ee002461091670d9a000c28c8c8d03de1b142c48c830f3a07f410083b507620bc417a82f305d22f1c64c8baf09c630bc2d9803b097203c4136815322ae1fd433d85330a7e01445ac4003801230848b38c8316c21e740fe820103de07dc1da83b70762018c64c860d000630fc17882f305d22f1c5d78c2f0b6600ec26080f104da090c0a991570fea1cf40ac815b048a1f6424d86310cc2060c3298651069a0d4c55282a31819000e0318c99001230848b38c830006313c0fe820103de07dc1da83b10016324c3429063175e00345e382eb00bd003630684c100c1002e031800b0006313c1c080091842459c6418c9916c2418c5d7800d178e0c6c2d9803b0f920d0404a400da3562fcc0048c2103fa08040f781f70019002e005838100c632640048c2122ce320c0018c4f03fa08040f781f7076a0ec45c680b51926418c5d781cd01e200d40d28c030e2e3e2c39e87c9178e0bac8b18c2f02ee2fcc49b808f08e502d60318c99001230848b38c830006313c5f29063175d018e0048c210006313c1d983b50c3a0b9c009879a801b0bac00640618b6600ec31991531f3d002e0048c2122ce320c5b081fd040207bc0fb800b185e0bbc17582ed19322f1c5d785b3007602547cf400b876a0ec452883bb181900260048bc700063fe46274009801230fc0018c4f07660edc0058bf322c6460c14b9159052a324c63685bd171a00442d78449006e42147db8685191a1e6c64c400b801230fc3ce83b3076e0d8c5be8a40801300245e3879d03de07dc0fe820100160bfc617826d063e0ed44f7400b8006313c0308b8d016a324c00583d707b2318463685cd0bd6101c43686a518f6114c646400b80c22e340048bc7016a324c8b18bf3011e000c6278baf01de00ec3ce822f0e022dac005830119321f5439b86f500c6102c63040b580c22e340048bc7175e00ec3ce83b3076e3ec42d78737016a2fcc8c18297052a31b42de808907b2002c0c28301193102d60048bc700c22e343ce8b7d1fd901860018c4f009a2ebc0778009178e00ec1d983b100160c0464c860f0faa16cc39f873d0e361f6465c84b522f645c408b400b83fa08040f781f7076a0ec402f400983fa08040f781f7076a0ec4184800a800707f410081ef03ee0ed41d8800300c20024005c2fd00bd002605a8c2100c22ebc00480ad0016324c8b18bf30766)) (q (ReplayFast.packedGroup 6 0x8d40bf831083cf0aa440c8709058a079c82f87810f0a1df43b487150eaa0aac156880f2172147c05682c300123dbc002823b046e180c869833f10b90b0e40c8709058a1d3415442ad9032121c43542ab858a032c12682ad100a0d8c35b8324854f093416141e78012001409e887c831b0b1c1e24139800a3fd4004408da45a0d3432b87ce801320e440c80091fee079c432808d0012060c2b6820b031a08ec11b8139054e2174031833710f205041ad8824854f04fc93e882483cf001400486eb03ce0aa4155885d10f604fc2a582a6855721940c081e70e120b1c046820b01960ebc11d8023046e005405e885d10d602cc6af8d4516fe0c7c30a41e790ca02341058009047608dc03181e7055606342b7887885570014375887b10f2152c0a082a7904a123c15342a9800a08ec11c903110c10a9e112858a83cf001411d823920620604430418d8e120b1c06583af0e0a1df41e186e511010236046818d070621920c6c23b04720014818808d0e362242046cff700131cb411d8239000a40c438482370ea6218441c887d0302083c004808d1c720db415482a703ce21740c688650dda1d9442741e78f321c22004c56b1072083c11d8239000a40c443081810e120ebc11a871b06c60da4432901b104a220437181e706820d6442e86430cae0024155873483cf001411d823506260e84188418d8ad61c241d7823b046e1b9c83b87850efa079c0c687328ea747f4384472d8e12008c00a8819017a47f441c82391a921c06059886a8c2b2e8c1de45078dc20f0c85f8816885700c438043bf8dde48aa0ebc6ef03ad0236384823b046e08e47388e7f05423912002c08d000a2192161c23b046e08e471883631c690016384884f0586001404685a5047608d42d0823704722214430842b0dc238e46008def1cc60934154826d10ba0efc031877d10f24534320888288571cb4432418d8c7e218a0bfc34f0686049c4154005811a1c2411d82390cca0de41bb842b0cbe05fc0f4818d0c2a226c42a888f1186212c1618343049a00143a985070a6222a23a9c7090f861f1c3ab87871862417c45b914f118d001630a88550856223c1b08709049a023444d82c3047608d411b823903ca38e46ed8e311c6a3ffc2e38097177e1d443d08da30ea61cdc18380051c85185611d823906ee063430a8838800b00143e446918b1a158a30ac08d0d220e24432425d8c2a46a412e46918e121db43488799849a213a3b6c42b10b91a4611b82351bba08ec11c8e3306ee06341bc865f0cca0d84046870923ea2194427887b10720d0c299820d0de61a4461980370b663fac8ad442b847608dc11c837906ee1b1c92743cd83d60f32046cff710fa1c241d7823b003a08dc11c80150eda213c442881908561b7c065821902ae021c3cc879b10ba093409f8cd1199a0d8c4308665011a21ec42f88388f37169411d85a1046e018c43c888302821b7c1aa8641248a44e434392a88f331c2411d823719a6093442e888100c6458443c476d9032213c03c842b8b4a1684215928e8d9b007400a86cc8ecb007411a8237002a41246f78e39010e16561378cec885708ec11a835d20361654215475b819a1c323a7ccbd10691d3611d82391d060d8c733474b8746140a3a2c0cd20f51cee09383108e5b0e14430471b90720e0c430470d869e430a384c8570df708dc11c8f948d9b49f404343e38a660f8a1d0c63b0742406c96d4665833219922fcc5f90581171636386bf072217141bd46578c8604fc39087690fee05841938657021a44f235dc03d0b621d92351d2850f664502089c03d02251a6e3ea803b1b71044e08983ec8d231b845c583be8d171a2c9508ec5086e3ada345cec11d9a10fc75941ab835640e2332c23b047219e41bf4661841a082c40e40e7841e14f424380b301cd194e51889931436494c51a46519aaa3ac422d8ec68c8b057467946358b620fb2318c6e70f5518a6314861887530ea40c18ba48c5f190c1a386568c233d346c38f2b089235f2233c6630436119a305c6ed175917de20e8f408727416c2bf408d872602322f7c35124a517261cb91088b4f0b6418a43dd8c2a0f722d1c21d039a07cc0bb4595825e0d741884589a2ee0f0a275c41d0fcd11f6137826b19d10f8e33086e10d150f861f0827504e2378a1f0cdfb04da38fa1efc5b5234d005e81e801687bb03dc0d1c36305ae1d3c7ff40bf88c6091c3cf8bcc811b06341bb402583463bea00fd133011a3c942248d76802f02fc00f83df07c2105c00b8e1f1c36388c231847d10e5005e012801707c22e6439f879323f203040ac408d8882023205fc01f07ba3ad40af841707ba0f8479283df1e423cb423a846310e5023622d8d8080bb16b43a6401f803e206a014d23704d618d200fc8530b46007c16482c5017e222200fc85319e601e41ee8eb500660f7c75e805d07c23b0c1f18ed3181e302c2d18adb08fe00a400f8025002e20542ca8589114213ac247848b0c06229444e88a71dba086487580cd0b5a1f2c3e8874d0e0a1c4c3c5808d01d1168e4298adb0b4e168c3018edc8b4f0b2416280bf10b1168e1ee83e11d6a1104761459fa06e3cec6ec84bf1ebd11f61ef83e1084902fe43480bf0b3e0c7440d847d003e089c9318845108e121413488371efe168c0f6882106ba401a2d1cf691091167e05f88690b46) (ReplayFast.packedGroup 6 0xb1c28f822b075e1b2c1dc83af0456147c36586c309aa0e046b744d58436271416389cb0933190461b4461858e15d42938a8086c30ebc1b0822a88bb0f8c58e8b250a562c42218cc8b058e147c36586c30aea15e464384310d4e327461d84b90a0231c2218cc8b190e0b1c26e8c53096e29f2216c51f0d961b0c2ba8579074604cc3568c8b187646546298c87236a31c21f1c3e30a6e148459043e3962a149458743cd92f225ca1dcc79913750ebe16385730aea0ebc5928b1d0a6627221d7c3a9139a14944e343a98a4e14fc590436b8aea15e48e343618d96147c3cc422b858e15d411582cf859e14e454742cf938e14844e142c7859e15e42ba82c7085a31c2167c5790aea0b1c2168361087e1114167841118b50d863018360861b0e8c0e842c7861a0b1c1b0c43918fd0b1e16385cd18e10c3630182c7858e0b3c208830d18ee10fc62d430d88ae111462542cf859e11442228c66859f31dc21c8c80858f15d42bc8fd9192e11745c8422b8ae615d411589df139214a44f4422b8ae615d48c581e71621060e4b18931070a24ca0a9c3590b8a254c19d86bd079904ee0088019014a021c0b89022827314ec83940eb861a039691c910e8163183c2d586850b8218cc3f487a10eba054a057c0d301ae047a023c0f1097e1262011c4d52329005617382e918690026004884f0e12206416280cb004608ac2308005070208ec11c8813110a21843328397072215b441c87af10ca10c429981830dc2141c1d480b3015e02c42c487850efe1dec3f29087208a0f8c38184c10c1a397c09d8c268013213c3848819058a008c0028235046e0d84004819d074a005403a8079058e13ac1ae824d0c52376a00ac709109e20641628009002a0674002802306c20e9400e8237008e0934667808706ba38dc1a58880808f1c244278819058a002400a819d000a008c1b083a5003a08d411b84eb10ba055c1ac80872469002602380091071011e4278819008e1c24162807500f2039412684ea81cb001411d8235046e38d46ed861902720bfc07284ea808f0014011836107720e94427870910320b1411d801d046a08dc00a80471c6a376c667808702ae049c2758da303ca0b3c09c869b1c85011e427870910320b1400e8235002a09340238cc501d6021a023c84f0e12093440c8217058a00141c0823b003a08e400a826d077a1e14075808719ba33a41b5804681d7055c27540e59c86368c167869a8047008c00283a31071008e002839f0cc2206433d856f0e2a008c0ce8015017a213c3a98709046a08dc065870101c9011e38480cb0e2a0ebc11d8237049a09bc275885d01d6018c023911310f1039669b80e51a8515be42787530f0a206400283810ade41a41de834309d51ebe10b820b108115be002856f10c9002600480048f571bc47c046cd88ba3ae21b2c4870a7641d2163c82500f2213a124c21901d106d629981b4845721c440c822b090621aa115c81904560d9412486cd10fa20e4332800507021c242938865058e41d2366c22b0d991996430866510f51b36002839110c108ae3a9836504922064366887d045620e440990bc8d9b092443e86cd0ade00121b2c005073a0d94124887d0d9b00141c0921710c90d9638487ab23e9092611386cd06ca123c11a82370492213a3d5c39d00091e7e30a817480db01c4036479b833219e489f84af06f51e66376863b073e1aaa3bec74f039d0a6605485d905311db6198864e8ecb035c015476386b641c2281c3a3031e154c28145a7843a049c0ba44e7872e169a0dac183208a06d40ec425b813e013406040339c2a33240198e2b09ce387a00bc01704b50b4e00b82d28eaf005c88644a7802e129a24fc017093d19c600b86708eab005c96c4193802e064a1c5c0170715189600b86248e9f005c86b474d802e4aca08dc01702351cee00b90dc8e6b005c8ea4733802e478a396c017224d1ca600b90a6823f005c08f40f9802e03e238dc01720191bce00b911e8dd7005c49e46e7802e410a35bc01719851a3600b89448caf005c4004623802e33c20a6c0170299185600b8f748057005c01545a9802e16a202fc5e700be48a495c45a5992e314c5ae8c708b43188c28584b28b171f647c58ffc8adf0e7c44244eb8b4a168442e84eb251d15661ea8247007241aa275c23b046e0d6c65e42c3841e0b0a0c6c21703190f8e1c483e2892f14bc27540bf8b5a02fa218c3890de50f0623f83c0878719b48e643a1858a4ac21b6d0530e510da63788fbe84bf086c12f43678ae6125a1b2d1f50e110ca60238c7c864b005c14f8709207d0c7e2b6832885871b7c346413b846604ea156c3e51a290aae1cb8f148553174c4af42a786a62a4a0f3c5431a7905fe1048fa882730c040024009873a2192002c13900120014384817f055621f443588190432121c8638865058e484a0bfc0050012168401184311cb604e43848237047221ac438887b083a39cc72682a11d4104e6427881902720aa438482c502fe079c153888a855712342ac41e7855608ec11b806306b605fc09c88950ade079c384881901960aa41d7801d002a20b4043821100f2050487f823b04720d9c1b28cde855704e40bf81e710321c2416282a9047608e43b141e7801208ec11a834103ce1cec41641e786aa22620bfc23b046e079c1a0834f06a21d3c1a080090476))))) (q (q (q (ReplayFast.packedGroup 6 0x22e1b58bb6808f45cc0449151061207fc1ec8bc307ce3ecc3e0400783fe011c25f808b07f22e845e481ff008e12fc04583f901e210b48b98007034a2e42003c0070616310a003c1ff007a011c25f808b07f20fa43ca874122e6106c003808907be2e6c7d89151179d022e0038c9d008e03c40ff84bf007a0c240338c9101161134227843718ee2e1c7ed916f07b2067437f913a811731c40ff8047097e00f41f4878b0eba1bdc044840f06120f941018c650f822f7c11b901f211a0c742c78c230c3a0be416985a51791011e1ed8007861207fc0238007089a10dc1fc808b0771011e0ff85b1007a13241f687910fb21e5438e862b05ed001e00381ff0b6200f426483ed0f2a1d043c5804701160dac5cc8bbc811707fc2d8803d09920fb43c887d90f2a1c743c5875d048e022403a85730aee15d430781f701de1aec8e487c505ae3f4c31983ad0e86082436e831f1f0e0b0c5a840478ebe1bdc2bc8089081e0c242bb857504760b3438383af18be30ec1dc81a10f8213545ec85cf203e0b742d4400783fe16c401e84c907da1e2c3af8089081e15dc2ba808b008e001c11885c1033e06848b98c4683430c2423f85770aea0ee45ed822b08c612620cfc1ff0b6200f426483ed0f221f643c5875d048e0f5430781f701de47247e986330b361b741298766800f022c0ff85b1007a13241f687910fb21e5438e878b0eba019c003860f03ee03bc3e282d70c6608248804007808e07fc2d8803d09920fb43c887d90f161d7c37b8089081e0c2426a9047077216fc0cf86330b2e31942318421000e0ff20cfc047011607fc264806719221a140f884eb033a072c5bc842c808f07fc2d8803d09920fb43c887d90f2a1c743c587ad048e022403a80f10c1a3e5c91f92610b16011c7e982090cfe3e1a045c1ff0b6200f426483ed0f2a1d043ea84ab061a022c117867f0342067a117c1ff0b6200f426483ed0f221f64044863322a20d820cfc089081e0c240ff868503e2067c82383b9017e45445e0419f97720bc45f3408b845e07fc2d8803d09920fb43c887d90f2a1c743c5875d048e0c242b4860f03ee03bc8e487c506420b5c3198209075a09440cf90b10ab2022c3b941a183fe16c401e84c907da1e5438e878b0f5a1e44123808900ea03c43068f9724c2011c7e9858b03423e1a186c4ab03fe16c401e84c907da1e443ec87950e3a1e2c3ae862b0112103c18482f718ca02fc186901f063a48041dc904709ab14045f844ab83fe16c401e84c907da10ae3c787dd1f5d0fe60ff8309089e11346229173172d0f7e2ba8579194630ec63c43db80ce324464e84ab190d0f6618481ff086e11342ba8579179630ec5e1436ba2a20222123c08922a2091a186cbd7208e2f42123cbc903fe0f7c39f87930b6a00f41848ff1048e3ddc1868b97086e45cc63b430d8af215d40338c91187607fc18481191eee12d42648437194231e2184c089082e31fa17bc1ff099200f408683e500ce32442b9857509223e5c91f84e50ac1033e12680ce845b24ac5848913090a2c8a0ffcc53082a02220bdc5bb0b3501f606f844f00f902de10a86410c25022617b81ff18a631fc5b7817b179200c42ba8579061208b45c880df061a31c4622842f192e022405b870b1f610c3606f830900ce32442bc871f1216327423185b300fe4682116c2f703fe314c63f8b6f02f62f240338c91009a45cc65c9169121e438c63884db193a321c5d9860d01e216cc1ec8031045a0c32184c031045a019c648890f0e3e438c64e8c870b660f6c3068309172201348b98cb918e2136c5d980f1061b48245fb85c7012e1f2439b842b0b361bd41fc91a0861315d42bc8455087a325c61d8c7083ff31fc5b7817b17920f942da841907ea4684137807f1eee037c0ff8b9085ef2dbc0bd8bc905ee180c6088c9704ee13747bb8b9108820daa17bc41118a507fe2ba8579086e471a0fcc06719222f148518b9c83e330f47e28c1882f7141c0fc817b0a0e07c417b830c83e3141c5b7817b03fe1b0c0f886d11faa3044401827b067624fc17884d485ef07fc36181f10da20bdc18491c482f7141c0ff81f102f507e610181ff03e207e461745079ff23f6c17e81f1060607e40e682eb060a1b0c1e7806719221b2c0ff86c30ae615dc0f886d10aea15e40ba835f067e405420c8603236514067e28be689d7019c7f48c9089bb116c7bb44d58776310a186c20303fe07c40fc830c89331c1c62f4431a3d200aa12ec36304b910b601e917e87c709ac60243cd8b66496a1b0c60d0c1e0d845e243b98aee15d460e870718d50ebe2bb8575184a1c1c64443619f8a2ef2186cc2f16de05745d942c786a22b22115cc1d183e118c60d4067858e15cc541822b06c20b1c361857507c60d0418683cd00ce0ebc1a983b8861b147c0f881f906190f8e28f81f103f20f8c218830d885a0c32218c2c70aea0ee21f1c51f03f210c41f18461826613f21f1c2c70a3e07c40fc857507c510c6163851f03e207e42ba846107c70f8c218830c88c3147c1638461043607c409985c9163613d424c891688c30b1c28f857515c20ebc2908b1b15bd0d86163851f03f215d411583610456147c0fc9083025215d40ff8577223a1c9420a846487732c7c59343af95c2149457343618e960f8a115c461058e272c115836113760d444c8422b88c2) (q (ReplayFast.packedGroup 6 0x1ffe75a8ba11bf51fee6c685ee8feb1f0c54845ef950a2a0c5358a870bde267a391ca7512ae1c8c54c4185830a3b6a1f0c3e107c51fce9248dfb21b63ad23f8ccfd04ee381a3f7c38924451fa61c38a5e8fcf0e0c3fd47e58c622a7a3f1c6c90d591f66090813100551b8637286e115451f56095811d0055190622684551ad90d0e9348a770686296a153c2a7150a190453f47c98b5a178695585e08f8f1f1c53b834f12b11f1e1a8835512991be63a786f88f8b381c5d08efa81171674327808a819f2a0c52489ff14b22a2c0678a9a81cb039403142a7929e29ac1538a848f8749ac92540b794ea29c453b80b7129919762a684ad0cba3ce49218e2a8f832a0c8128a6a8f7f3cbc7938d788f731ba434e82648f6f398c74e8ea31c723a7c21b8ea08f6b0b641bb47af863212bc2cf478fa0c61aaa2c3c5870f1e34e2229c319224a0b9a21cc4530872112c6b947ad874a14b616c928a874f0b3c58e8b110a5a2722167c3a7059d1e46115863c8f1f161c69d477f8efe3b2a329cb150ca62b7c4e18b130bde2c42136cdf71c7a09b474a477f9d8610e476d477382fa33ba038c071029610123b3d28706790abe55b82ae8ebf0e9416c837e8df30dac1d246c39cae394a156c2ad1a1d171e72784411ca910de21b80978b8e025a231c3a505d21b0a04bc09708c61be43e041ad876a16a42d2820503590abe50c8a2914460abc50240eb876a193407587538bae02223a6d05f156606ca20eca0b1452250417b8a2a819f1074067474386f61d0a3a4c0a500551d063a0842e8e870a543a0c011018d16862d084e48e7f060c49c46a98dd21aa2189c20506251a762f486230d391a4e34985cb0bd5065e2e381968e6f056475a47338b4a0cea38fc5a5212909660fd82588e330edc0428171064a091a38ac1fb065e0afa211c423008205e22edc5db0b51199633283a48e1309dc1398de48e071ba40444701a3e2158a37fc00301111bde379837e8db308ac11784e4887f10fc7a446638766022404586628247048c01540c581320312365c6c70d951b568e184228da310dc6c146cb8bb61692361c67924751aee001869c8d4f3f5c2e78fb502751a561178ec88c271a54309469f8bd21ba4349869d8b4a0222283c0190a0d1a6e19e82e9067d1a5e14f8709076e022415f85a504d119ce06680e68cd71edc2764669821600aa332c2e906fd198e33985a88a0f003c28346618f6216a20f0c1e101cd18a62648d948c4b121456e4621842a2332172c2e506fe19dc2d4461fa01232ca30ec2910b51186602592088c271a7c044460d987237422e2cd2d1a66110469745bb8992131c79b45a58c9616a22cdc5d501110a3614785a884a70a7c38482b3051a094a2cbc14f0575163e2e785a886e70dcc05290b28b1708bc2d445898d261a7404445798142036a2bbc21d039915d67d281168ae7000c033456f8bd619a42d4415d82ba3482128c2d704a217aa2b6c5e71b1915a632782d68ac3179c00f4559800a14ce374852b8c461aa2290c00503ea07b43a681cc82bb05746eb433584961e7410283350a370b5c2d4450780361892280c1f503da07420c3c5f5030d03e604e80f91f4513ae1158205063103e604e81f1037e01bc07c42538c2a094a26ec69704550df6002837c89b708ac2d444d582e205ac11844aba18e030a24dc04124110df6379837c893308c406044318d061a247564423801202f4210c6150e310ff6149802a87f3064c28c43ad875a45921fbc6bf0d9e181a1dec74907790fa6377860687cf16fc1e943e39d2e381c1358e4887bf381474a826b1c8d0f6e3ff8eca87b31ccc303427184e209d46f0437586ea0a6a1dccf4f1dde39dc78b83dd1e810ebe338851a875b4204383436f820600aa1b5c195032200aa1b0ce2514d23b1c21b8eb886af48b47e38f8e86430474095832482a70b641c88152863f052c0bb431b864a0b02035c06f00d6019a186c5b520990c2e2d89058861313243e28ffb0c690be606c8c2c85ef1b8c9268f8306ad04de3318387026d01b60ca8066800f001c036413b800e04ea178c00706350b5e003836e856f001c1fb4253800e126a128c0070845005e00380168237001c08d4247800e48ba118c00712b508be003861e8457001c95a4147800e051a102c0070c4103e600380f88207001c0814203800e43b20ffc007219107e600382b683e3001c7b341a1800e19aa0cfc0071f31022e0038fc28113001c36c4067800e0812023c0070c3e486201fc35118b9001e003836b1791001e0ff85b50612001c227803907d61e543a08b98800f00fc5c884b5000e019c64885730aea46ec5d9403f9722022420780671922011c04590a303fe00fc02086d5023244ec3c5875d033e317c0f88bd5046e01a480f908d063a163c0d08c1a83e3022420783e2833f45cc0cf8c70834303f4218419f808e07fc01f913b0f161d7c37b80671922022c0e4808900820c2421b84630f822f6c0cf8f7b17a1067e04580890daa080c84682bd0112019c64881c9237d022e0038bb2808f001c0ff80470b5a16c40458fdb1739022e0338c9103923f6c0338c91179645bc5e740478112103c8b98041000e0c240ff86d5008e407c846831d1fb60f645e08bc3173a07e41f384630f161d743af858f17b62ef45dc80fd013a1892023c089081e022c023836b1781) (ReplayFast.packedGroup 6 0x103c04a85fd22a2061c03a81ad12ee0a5423a82a7203e0452153d10f017d0a562078bed05f2465c74b41ad8bfa1804004829517da173417c9197035a200c4124295850a14520d7cebd1cd63b2c76180971c7d065e6ac8ecb087a3b0a05bc7b10a8e277a047cded1a9e3a3c7488e951cc23a4c0478196812b002404a86e91f02181c7df86d7016e021404181af052a05c40b585db05e21d3c7de4295812a1ba430381af016e020c0af927322a21054211809f06c2057c14b41af881e0fdc05b90d524fa0254374860702be49cc7c09151082a20f41548294816f02548a88415030e48143748607001202dc39d418780223f8a05bc6e91f7e0e7c21a4095816e021404a82f5054e061c8468095016e020c8a884150d66465c211809f035d108e0048fbd0e52108a153c187211a025405b808522a2105415382f582e205ac2ed80c0854f1b540cd809f232e06be1b08296830f025405b8085030d025605b9151082a02540d7908d054e05c48628434854f1acc15341af881e0fdc05b90d5010a49f420a82f9035e41947ca86eb203e0bd41a0833b017d0bd612c80fd212906be20782f907ee435493e84150ada06bc154c341017d06be2fa83f70106021400481af1efe1d5c08e8258835f002480f80db8f4a1cbc30e4095881e0fdc05b90d524fa105404a86f104463e043038fd502be0d0441e80bf950a2a0c47a8a7f0a0a29ea04ac095211a0e0405b8083010a49f48a884150eb200248cb86f9107a02fc14b816f02e219940e7851f0f8102fe8cb908d0106105420783f7053202fc0b8816b0552181c23a86c50142036c03340bf907a423c55b80be812b103c1fb80b70106021493e9151082a00241db836905f21be404a8171048e06bc30d8f94835f0acc2b689f5150623d453d848507b50256041800907c6407c04a80170f5902de05b80412346021a05bd151082a06bc05b84350de2181c0af883d05e910d68cb842b907a0b2e6fd909d1d6902de0d780b7082a0fdc3ac836706d23e54832902f03ea07b40e68285059617bc19dc4ad1e72364c2278f52850b1f1c68d41afa2a202dc20a840f07ee01d40d7908d053236341428a8513ea253c47a8a870dba458453f910f09f60b861af81eb218906be05b8415081e0fdc3ac83670bea0da47df82f90a0e1b6c043801100860cec2ce829b08560b841a08f6b035e0b2c21a87fa8857454481a433b9576363454188f514f627d44a78a6b090a1d6a17acdfb1d6a3b7473585b5085647e2142cd8d07ee1ccc3788fe51eae04561f0841c816f454420a840f00ea0a1408a82ff060202dc16a86f10c0e057c3f942d5a32e1fca05bc34107020fdc3ac83670bea0da47df90650e2a0d7c36d81f503da13ec3af81cf0a3e02dc90f8722822b454420a8115211a0a9c378860702be0a52153d197052b20f414b4115a2a20a1420a840f07ee1d642fa83691f2a4194283902f203e07d40fd8087221e04543af833b00260bd432e87f304823b242cf82d50f890a161c08415081e0a1441f908d05320a9c1d8839101420a52153c38107ee1bf4153483f87ee17d41b482f90e2a13ec2f382a79b1a0a9a142c415081e0a1414c87330de20e4442d86068e6736344bb9197017d0a1620a840f0bea0da4283808700860a145078d8d12ee056c05f4285a2a2002414785a9022a407c4018284822b045441e873290672c4458084851219205e79b8f3b098e372a265ce9709960ce205fcd4f1d2a3a3c7488e9b017e3a4a3d2c35b0e5917862d687a50bc11f7e6f98df51bb637dc04b8de68bb7282411886c50c0d0b1e00485da82770b1c55c834b15ed0286050813a8c370d6c80f46099e723cb42288f3687c73dfc16ec32104b10a5e75a8dfb07c23dda142c3e3102d098e70a826b1ca1090627284e90aa212ca08ac31d0c120b7418b861b0c7204546b584cb0f89045616a8263095a0a5c08a82750b5e3bb46e58eeb050a090216ac83304ea0b54467835512491cce16e83170c363ad46d987ff097f12fc76942a385460d82368c4571d991b0e13b8d16866f1ccc11b83368b8f13342b3444388723d0c6c584431e5d10e621c86d0855b1f7c2ef42a38b8e0a8c36182730559171e6848d1104e6171a41ec83d1aba41b46ab483d907a3acc22d8ece907b11542278eb8907709d4679483786c234141518f0b08823c4a151c2a3087609dc1358cd6906b006413348339466286c1a989429063159c2b1850d09c920be7d385de905b08bc27c48179ad23bec781844f102d20ae2a389eb0a82277a414ca33141a286a082c10500cd03d607a90d11f39209674a8e8f089e353a410c821137e0e241c18a16904326544c6898e8a8f150c2a38b4e903f4a5c35b481d850613aa40dc59d0bae2066327808884e309c480245db8d6e176a384c70919ea39041378dfc8f6315ec89487b08b43168427447bf8ace142c27242b782060ada3d8c1dd0a6e14e44e646d18f7e3c9c36846e78dd21b9c31187b0902f3bec7bb8e06902b255c54f835314e91aa61da86e90d3a181a0ccc6e9073219bc35486ad05de18ec61481990abd0b0e1c382c29027120431848098dd21ab22cacdef0b2a38e21efc2370b4a407a138c6c70cc1079652b8a6f03ca291a136c3df04e209b2403c06b04cd1fc63f88e96900b347c71482771db51c263848cdb04d6332a400c0292449))) (q (q (ReplayFast.packedGroup 6 0x96012804f0c0605e40828127018609c2027c0db06d200940bc804f034e0414832919703e23db414088d9131639ac76e8dfb04f23562140c02503e23db406141f186d2036c01281a720ca465c08281f084f302cc2e083d283e328044f989ef068e3a5a06dc239004a036c1da814903e2173c30085fd0b52081419b41f1804a05e40d381f1020a0a04208848b0bce09e206dc02502f2069c0f880db06d2041414089ff140227cc4f789fb11b211fc10b82c083e308e4024809d22b218540f84281820a09c68ef88d881b708e41b4802502f2069c0828f4503de087487e827105022b94251864d04c2036a140c2810822122c2f38a0113e627bc78089f484e308e42e786010bfa16a411782708503052c83e828107ee13ec2048f310ada3dfc30682ae86d3066c01242c1868e204213cc01f13e9069e0f69018820b00940bc804f0209036e09580da82bb0a441604025804a180c00181a71ff23f6c027841923be0fd446c88cb11fe24042c883550dc633f4351827311f6057472441a7804a180c2ee8105034e0a143628cfc834f069c35985c30722151a0aec5550b1617e2012c025081a104423f848b04f204147ed804f06d2187c2c8864506aa057413d86eb1509191667e929900f223d22c8ce970c8a36ca1b4c95712a2232c4ac894f019a0864875861b25321f4413d87131a4242946854279909a27fc428893b11b2496450090eb0dc61f3c3fb924d13de443c4fd8811050a069c2e181531316280c85d89f0804b00947fc8279020a27fc36588d8820b1fc4082859084f33c0c765828502be1fb2082c7f104f609e2012c419004a3f6c19d91df11e9009601282850de20da4303923902be0412375c45b1a1500967038efb004a427232ec47b01af035c133434b8cba25641a589488daf17ec36b444188823d1a36bc0d905811b5686085a88817139427484f10815162e2fa80090c02162c2fa86010b9e0b5c32680d480fb016c03e449f851e127a366c01900364a7c003410182020b9a10fd239083104d610f9014824704d409146cb890e27d2362c8d91e06038c74b427999e609e46fd45f99f263cc470b84f68b2320ec664455589460992286c44f1e1d110e5898adf121a28944b88b0d0dca45821c3c4430aaa2be41c38ace888f056450c8631145110d636f909a878320341e08434888715541c4838315ad07f60fe84870902241a0fec1fd121110d62c88f3d08aa35e2172c43508860b94223449f864a17e20f3c1e713bd11662cd849e86cb239451a8a1b06ca28c221ccbeb08f10b9622c8d7e81e7084407941c583e610e20dec1c5037a019a14bc4e90a1a13920c8c19105c9041608282968597041416541af8efe06ba346c6cf0d951976913834914b5194601e9056820b3b7475a844d1d95040608081048c1b3dfc8cb45c58b8a1834224845b1b9118be27284e90f461424827450d8a1a12ca30ec61d1aa61b3475b461d8c3a115c22c8d5c8c3b3b8422d8d5a8ba318743284243848613a22cdc5d10b35111e6ba84471e4507e619781f8832f065c0d740fd81fa26d221ec70109c910ee317843b087a357221dc45508763552317cd571d821124767443d887a3b1a312c1a507c10a7614e85ee8a27144c5f5461d8c3a433c6ae461d88821872250c4a1223518762248d528c373ad46ac845b1db912fe75a84bf1b65182e25a89608bdf2fac289918286af2a144a78a6b06ae2a0a25bc4b71ebd17b61c28a148bb7284c50d8385146916d676f8eb509863b6a2c3cf0d213a38322aac9b713c60e144de4547931627fc50182c313e114166f78f771d3913fe6f7909d1d39025e3ef909d1d5e3ac471d8eb3012e3992265c3091bd510de74a8e8f1c6e3a4473084371d2512b627484e50a9212ca00ac4e50632042400a84b2811f105c047437985b20de221cc1eb039903e68be80f885a71bec169438b800a0e2a08dc21d023501ee13b807a886b11fc21c4309807a0c221d4c53d0751108e372862e883b1b9427f43e189921ce21efc59d11d90d8637d868c85eb083c7d642a9801200aa153c5e9052b00242d44247876e091a03dc03100f5049610e812484eb4a8c3964263800a1cea10fc479247106b6482862515c505664718a28822b27d454188f514d629ec24280bf859218c2047c187240a023a04aca6f13f20b2447c408f811e0d0420a840f012a17f40c38075022a3f940d68bed02b20a9c80f841d017e173c06a85ed035d02fe1d885fd001217ac37380be82b3061c04a840f22a210540478115035a2fb47f283b10bfa180439b821f0bd6173c16b8263211a0562131c50701fe3e5210fc18717da10542fe860122a2002434e901f02b3056475d826324d906b62fe8475185a17340f6860b0bd504561a085fd0c0200241af83b50d5217ac2e585cf0b9a0b5c23a832d06620aec8cb8737054e163484581e90cca0ddc90387b6811f061c902840f012a18040478fd503da30b410f86b31fca0ec420a9151030e01d40048bed0d26067c0d681150b3a0b4c84683e113e9045603a83df0b4a04520d6c5150e6e161c13a8a0111b227fc4fb898b0dc619ca047c40f052a16340f68c2d012a180484592c5082a45440c38009035a2fb44bb82a90b3a173c1699197011d0aa64bb86010bfa16340f7825103da105400485eb0b520f7c2aa822f1efe40842654295882a) (ReplayFast.packedGroup 6 0xba417f82fd0bfa18041a085eb23722fe434985cd06863e548cb9249004e422c14b880105010a5e0ce924909d2090490d80ed0e6e16cc2168eb4804f0e94231875f0186009c259829708850b96300835f04f317ac8dc856881bb17f43008603001209e419983750c0217ac06e835f0daa018a06ec5eb0b96173430083b11fca412c86282d7018607a42788f910ac614bc26f83a705ca037448643758c061062199c24b065e0d0c3ce81ee84f317f4300838d04f2079c30185eb2372173c2e6856906be465c1da86d506ea0b5c19982f11fb604c418c42f18e6e481c7534279871a180c2c5926306be0ed42fe86010bd6173c2e682d71f2a09e423a8333232e1edc90387370d164694178458b871a180430185eb2372030c2e785cd1f2a15a41af919706ea1b5a2b4c3b106b215a21c6c6010bfa17ac1a1c24b0f3a173c16b833100190326903838d0b160d0c29d80c881e701e4079454f89ca153c1ef80fd09651cb611788188b2f118c2b1428382e202b4141872c81c307f427480e109c90dce1db80d50b2e0dcc0a344cb8232132c6ce45a5801e006c200423b8476169233bc003045507860f086748587477c161466981061e7a298c6770ac60714298874f0cd11c7e00187908a5f064454e89c913d614bc4f4438785ba419219cc59f09ca0ce405b83870ace3aa221ec43d0acd1bae24592de8a8f151c75a44439db21cdc22146cb8c86086c615450b8a16248c2418b2c8a171204243891481c3158c285881881bb037407086ca8d3b16d40d58185138508ee11d871e8bf3101420c40db81b601e48ff44bda4da12f22edc9b9090e47fa1b2ca250bb60d922c7c4d9231d14c62fc86ea87530ed434e4191875214c2013c02703210576068815c847308e42c747338cda1efa369c2370f711a9e25a87ae8ba7174c40d469d8dd21a7219ad1630d4d08ee11d833489471b4c202440188021a0a046c9ef094627fc4c58a011276082c371808c81c7290c3188a4881c3038c0708cb480db139407e916722ca145c036802a8daf1edc39b8f2888a702cc47c4439820e114a1cdc72501860e6c173429988721b5a12bc25705311cb60b5808509311c6e192871b05791c8e04286fd810600aa37dc21911ad14c652785308dd7062c05546d5876a0cb416b44a59b663b7c2638eda8867008408584a50865035e23c923901ad1b4e28b87350ec11b2e67a80df1ab51b166ea8f6309823d6a191d1df06450ebe62b818f075d1a8e057847a87bb39ac7538ec31d0e0f7476945798432472a1b7c009014215e41b746838a2e11ea33bc1930a39199e7be81dc8b6736745d08db08767133c8b5436d87660db4410407f9c123c4467f8e4b0b66038c03f46639c02390c1378cf68a632c942988b5a8587200416142cf859e0afa0dcc3b7045e079c38a81b889df09dc68541438c86050c27787b30365192e627836d02322eea05cc07901710c866ed90db1c7503767668d8b01ba3462167c3212121079e7f082be83bb0b3c0ee81e681af035c23b43af875e315a322ccbb19de33a41848cf68c4b01e467945f983ea07b40e645ed864a0af2051c0a317d9164e7538db31d0e356476f86251d6914a62fc876c8a2f034c3b243df85da0f7a1e6c5930b663e7c8a983cc838307ac35c41b98c8a13e2033c1c10372019a25ecf0b0232382a0a6c14d067d12de70590db1e150e9e25e83a70986145a1d3c4b71e75079e16781e7074d0e3651e85ed143907761d385290a8627a205bc0b703b90a065128a31071a0a02322c6c70d9e1b4c330462786b6023a28bc4b91e690c3e313830f096110d628b855f05c90de656e890512ce2b9c03c843486eb19dc1bc4131818604c40df849885e3070c0dd82f0814b02941ba451d8ce2147209dc13b105118a600c90b28c3f29ac4078a82871328645148a2d132228941c4866688d31ec42348b248c131ba413186068b4b1694847457d83fe1b5222fc2311f450a96535894f133e2a1c53e82a515090d2e1a59220883720f40f8c15f0c0d032624382190afa1f343e887a70e26117c0f88249083603243b0459194f218c4550458b91d6237c1c288dc890b26a446a8485134115b67568eab0d063aa22aac6291a61151e68580dd1aed13ce004881e8947236c47588e91192239c36e821501190b0e47388d311d60b0c46e429d81520a72191c8df11ce0c8c475440ba2b21d4c8e843ed8be602621e9c8f30c6223fa1c1c609089611347b0436991e624041a988ca868f0c94033434391d628f451084870c610cde4ce80b311e50b065418a7b090a23d2157c9f313fe204c4fb42819436317451842798012198c36391208443082c46841fd89ca13cc20541f18492383c0658a0683df16a43aa882c835b16bc8c3418383fa06b20acc5ad105e0fb2082c8e1145228ac0ac8a270432204206dc1830e7e25b41c18964804b009493e810501b600941e8828508221bbc2fe858d258a422c0f681ef20c6030c12886c703e2465c169859d23721a5c557918083e33a542c88cab1195036e012858d03de041401283d1050a1bbc30185fd0b1a4b14845841903da030c12880db232e1834169864b1e61069e1a19276820b041420880251fca1bbc93e8607050a057c74b4105804a49f401283d1050a1bbc2c6848f0c0e08840af80c301b7209474a8cab11e9013e0bc81270185)) (q (ReplayFast.packedGroup 6 0x3f419682d925220ed40d080090d6e13a420c80c300aa08e4879840303fa1a4401586ef03d207b40ae845901d602aa11cc4e5096612b41218238852f0c0c2728491004e015c13880c700220bac7ed835f076a023c20c83410012035c87990e70c9a078c21781a11b1a0546543899f14d606d454040d7818e004c008800f080a18bc2d080d725be11e40a881f50e8509c6138802700ae1bc41ae8009011e181c20c85f109e60f7c5084271a4c6009c02b86f106ba07c425a808f0c0e106405a800f22f2031c20d87fe848f097c09c896882333b9c6e181191e3109060798c5d0171075e2258eb8819f481c06740f392ae27fc47f8a9901e62a7a05cc94d13e623cc53b80b914e106e6541894f150a23d453f80b913e9033e282925f0b2902364828c5d1221015e046812f09d2139420b85ff0c0a42443938057043a1544238804680af023409784170e4e424430284e90a3e13941ad835d02ae122c247847f096a009c1a080090186075c33d83c3033214ac8b2838105fa015c03d861f0ba2017c0679075066d01ee69b8d531a520c346a64057a32e056c306805f08e6184413490db079a015c0b6807b1ac10426418823f068d0236245848f004e0d04004808d082e17fc302840d06be443c1da810906060bfc099852b0186135c40081150662186c00f91970b364aea084c35f076a18142ff847f068213a436c81090ab6154412080210e4a10bc138410989ca13a41af83b50c0a17fc23f80c30452042402a81b90786011c02882510ba20d5a0dcc22901860d044188245047e06e48cb8325048d042606184e90a3e0d7c1da834100120bf417580c70a56004c41882450b420dec0dc808902b618fc0848cd885030ba490d81bd01ca015495f42798c360d5a138c1b904a3007c0ad41b98ba206e2046c02700120ec43788359011a0bfc1cf839d03ad02363788027001214ac1ac86f10762122c247847f004e002420b85ff24c6030c0eb8303011a094440085610019075e2ff848f09d2139436c82450ac616a40eb849d0ba506e622381b912222c8c5718975160e01e457f874482ff24ec4c589ff140223644268851140627c485d817e84a3253c52989f5150a23d47b48a8282a31a3419f81fb02a24b7c202423989ca13a400482290e0208fc0fe86cd094505f63b9817d198e09ac66a41efa1b617847178e0303ee36820c2c185089a190422a80db195d06160f780db196e113c0c241ef8a1a35c206dc0db1041075e21e85630e660b1a0dcc63106f101fe68287c900fd06166878cf919fe02c4670416d9a1e341c2248cae8287030c0e1849882730864310411986123c2a084c9352422287c408877512a903ee3e18541154103860708df11b62477474040e18232132c70040c993e6280c09c89fe804f17f4013407d8d9e018c19f81510169009e013807d0c6e0a9a03ec0270c0601f4047835d0c4e46e4064823901aa465a064c35d010a020c0b8830105de0c1c1828009237217ac1418239068a1cdc1c580fb1e5213fa03ec009004e180403e830105de0c1c1828603237217ac11c83610c7a0d1407d841901c2465c06481d701860bc2064d1b904720d848cb85eb01f60d042ee82f1015a20040648ea681c346e411c85eb00120ec48258ff704f20b5c061840309e2015429884e080fb092c1a1879d09b5009e01386e90c0600242fe82a7075201f48a881e7011e05c41ae828301c20e64352837309d2465c924818514f903868a880a1800613aa03ec027001217f41d482a70bd21ba4301834108320fd479881b900fa0bfc352839f23821614274835f232e1c9c92481850dce2c345888abf02862c4a03ec603083217f401382a700121ba42f483a91e6206e431186ab0212028433083b10f3a313c1af919702ae301c60a8b6516ee16c403e40a18006009c37485fd054e002431186ab0212180c20c85e907523cc40dc83f50cf60814050835d232e0382084c0ad1fb6030c0e4881c81c303842c940a186820d7c7f28ff501860282070c303011502868ef80e0804f009c0b681e70212189c80f81ef072e09448b180a084a345447ca82d48143028485941ef804e04240b6808f0012021404186f9074a1bcc5fc86648213009c08481e782de023a0cac02101420c6a084c0270c4e05b41af8085010605c493e91510632189c80f8283237210e40848021257a0b9c19a819506f90426004802b05be04248598f95067105b6013835d011d038647788ff11f6050c480408b900209c2013c02724fa180c1a0800906ba0d6c30085fd0116052c1998419059e465c070830302da0942070c14b0bfa180400484710e4e40040f7859d0b9e17342e58f910cca030c07085630d39022e2fe802706b60d7493e86030682106479881e7232e022c181816d02d2094617f812704a20db45ff425188be080640083228117009c1ae835b0c06106479885fd03ce1804128927d0e4e424480082810402022c10e817500e22e2496f408b8c02022a140c5fd0c020d7406382fd1fb60bac00880130aee3f5c34a8377067108060048319095e0a04100860d1db2192a140c4eb0c9e146a045c3a5011617aa128c35b025e13a439386d90c9e094206ec8f111fe23cc48184671201009e2fe86010c06002406e82fd05d2009c199806306be412c1e383910b1a177406182c2804f180c06e82e506b2) (ReplayFast.packedGroup 6 0x13742d441699bd611f471a416382d207120a0d151004901960a089a900ca49f449641418af607bc032892d0282101c4ce41419316235405f8351135502261ac802480cb26ac03281ef11aa26a40b189ad011226940a0898b00f20d5484f408980ca07bc044864d133201940b289a88113022403281ef133a01944d488d502ee262a044c06503de06341d886f10112197c46a898b00ca26a40b189ad0dbe08542c187cb0f7a01e41aa8f69213e26640ef82111f26127424881848423058c4d68065135208544d1919306b20e041e54185934e2a74822416382c620e4311416382ae023c1088003004a058c125806502ae06340c283310e0508461088163131626ac1aa806513521b8c10a858310221f3c4d287f70366196c4cc863f02aa443c20687671cb108460ab808e8403183c077857482ef0d3c05f416383de019646a898b00f2089c4ce834f02ee084c03289a50282058c3908781078a1b944d540659356123c46a818d00ca26847f2899d0dca0884066870d1315019624483ff00ca41e423d418d935606342f9927d090a26a44d0820111a906364d5892d043e17cc4d085f5091e23544cb821113462abc2878fe5133e26b42a4899d09061b744d383530f520632108c8d5125a087c24785f1135617cc4d086cf046e267c06184830472152c4d6862d042226942c68f5503d61dbc27c85090951084631686dd11aa08444c5835500f244da11cc92d043e17cc4d088d5133e120c24789a7245217da11bc92d043e1b042c242218906267a10fc9ab1352057c2f98221134108060af8219046e3f24100821f1259080687587d70f0e267c100899d0c92262a11bc7130fa243aa110c8d50dc6087c84d41ef935207bc4cf4201a03626b429d8200843f01e44c542018dc6235410c81ef0b021f3c3fb8407125a49344cc81fd86b206620f7c48711a9058610a839302c1079636087e283c73d447a941b9833606660478024832b18b432c925681f30acc07c408180620202064d20d0191061649689a913321dac4d5417788d6262a035c06b01fd032606489f482db1114792415d899a0fca0a8c7e514ed04e625280b6826b1a1c2188ee482333b843428ee2822b1fa453c40fb81f61172084ca6f18ba2a42082c145051103f60f289f881f703ec3fa40f388e609dc075cd1302d903962af84350781028e6b580a30a29037e06f85390a6e26b2039c23700e600aa06fcaa10a8a26a206dca91242e29ba06bcdaf1bde3a741868e7e819f115c21f40c78b623e8205cc615023e05da05ad08d197902ae73c8f1b1de23d847148f5b012f170412e407f855e27d203ec25f027101ee12f824704222422038ceb91dca3a2c1848db680af280c29f89fe808f08241104015a11a087a009c04706b604bc2728015043a009c02b82710f1a15440099151050644948b28085081e407c0ce927d096a0d0403883b70bea065417c842f1b1a0452038c027232e20f47e080e114a629141268320802708740ce84e502ae12d4004909120021c9c20c911d08e2001c79880130c2a01c438380b5018e026414c9197107a3b2c03d864500db037c47a4015808e04bc272878d24fa015c013801505d201b424e84f325ae158a036c02700ae09c4023812f0f1a139400a82fd01860d6c93e800900da407c2078083010a01f437483c3033201fc1db85f50c261b64327407f83e2181c7c0841b2452216c04b407d887a165c11f83a507fa16a2036c02700ae09c4023812f09ca005417482fd01860d6c93e8157096a0d04004872708323cc403686e907860664311872d0be617d4914885b083604140f7817c80db3cc4061834104010056023812f09ca1e3493e80270012005424e85330ac50056023812f0f1a1394061835b24fa002403e915102e205ac0418085063201b41ef91670a9e0054084836e80fb011c09784e506b649f41388057004e424420c8f310026031c18c83df01fa45949488707002a127c1218293232e43a46c682c11d95004e00780110026101431792de808f09c402b84b5004e0024047835f08320ed402381330aae13a4272855b0aa201f40aa927f03c6095435b807f05fa0a0203fc5bd004e023c20c840306be439c0ce834101560bac19582d901723f640678f171d4e12f441b807e819f481c151920c8173002402a802b02ba465c41e80ce8157039403183191016092c11e8fdb0e8236341289207023249b40c1827d04be0ef203ec13309d2154428f84e507ea0d7c1a080090e0e02ac1c0807c8157035c18c407d81e6487c05c404781560bfc17482fd04e2015c1af83b5011e106400480c300aa011c32680e50806078c12a81a100560e9437c82910ded011e05582ff09ca13a41748271004e015c1af83b5011e1064004807d04862fac0238aaf0b1a0e940f486f6808f08a412286e903321b3420280b508de011a03ec0c305d2023c20c835f004e0d0409a8d8d00fa0fa40ad851f07ea0902055c0ab04e2009c02b835f076a023c20c83410012030c06d90f30c9a3e4c0f1849109a206841e0815081b7030c05582ed052e015c1388027011e10641fa84b5001203ac0dc8aaf258a16342a481e917d61bdc06d8f290b0d036e2a681851f9a036c25b41b981860cec0dc40eb8186023c20c83f506be009c09a8d8d00fa0fa40dc40ab852e09c402b835f011e139492f831907be)))) (q (q (ReplayFast.packedGroup 6 0xc240fb82090eba480c0c0920101de08cc01e83d503360dc4039805901261bd20cdc771032f1fdc9264193840e480a048c5bf01223fbc86883fa82f7340469186851a41031e167835e80e71cc43fe924c80db1b1426384bb1ebd014e40b85bb098a3d8a01cc0c70c69002e011800b0606375a016c4110c0d002e18283031bb216ac0cb86850016067c22d80390bc61f843c983ea80173f6c181800b1a5a104400583031fb634b41828dd9032e0bac69581a300da349a005c3030016372c209817b005a0c141818dd9032e1a142d58961096a18cc3f587dd00a6177c2f185c108aa36aa005c30300163302036c0530059002e181800b1b96104418283031bb2065c0d1802d00da11546d580538bb2014a036c305060637640cb817b0d0a16ac4b084b50c661fac3ee85e280a7258402982fd05d60c0c11a80a90bce2fac2f7829d0bf6169488d819300e60cbc219400b86060bac0058dbb082201b46de417b860a0c0c6ec82eb02f500b618283031bb20bac016817b8c1e36fa016c3031b9e0c0c2ee8fdb033617141828dd9032e1a142d582eb0b7e17943ed87e10e1e06bc6968dbb1b620244119802d197e103c0ef8dc702f636920d7c305060637640cb86850bba3f6c0cd85c50b7e067c01c8dde833f0c0c7ed8d3083370c141818dd9032e1a140cf860f035e16fc6ec8961096a066a0d7c3031b9d068e30580b0805b00b420f404b809641ba0cfc30305d636fa0cdc5ab055a18ca0bdc3d702f5065e18182fd1b8906261a4824d04fd05fe2d4862305ae1ab204bc5af012d053e077860f034504c60018130803b00740a7407d860a050203dc07b0af601f2023c20f008d05d610d86fa82cf00142be414f801e100209dc0230c0d04e611292a6826b0a6c2e98417228504660328e2111b1040e10e877c80a312d42cf91750a12167402884b123ce040a07ac44901e9045e0ea8064820f012406040e58ada04d408c40b98b820a841b18286816b00f408b8ffb07dd02ce0bc849b0b45028e10e80090aee041c39190008137087400481d103aa400404d818900821bf2040c2c1010223fc24088f68103120c2438a8a808707ec098849900824242011c0230086028c04080030012084c2f5819f0b9e0cc47ca8359232d010e01180a30102180c30085fd0012009420a808f0106021493e819b047605248cb859d0b9a173c2e5871b002e0b4c0688a9502b646b40f680b901c9008e04086030086009c20484150c0604e47fc80a30102000c30085fd0012084c2f591b9033e173c0a7864f001a465c011904b005202cc0bf40238a6a052c111802302e9028e04086030bfa002435480b5008700240128415081e023c80f8083033618348cb815b034e0964021911b239e028a05ac5fd0006180415382050012180c3548081004e3fe420a80b506be01ac2dc8211005102d680d8027082a17f40018601054e081400486030d5205dc3118081232e035495e90b318520e643c790008103000c30186010bfa00240b380b50276009c20a8139010205dc15386a5045e065c17f83a309c640043338eda832f0e7c1af41399fca49f41af40818276009c20486030bd6173421280b50bfa059c5fc800d00060024109819f2372193c20a8ff90c0206bc01180810b8e04e40cb4081a4c6020209cc52f093a1e4409c4197832e3b320d7c425001214d427b835f03e607ac1ce851d0a5e3b2c34881978e1249b209dc025011e066c05a901f081e10540b38603027617ac0cb85cd156e1cdc90d868a827700241098025011e066c93e80850106105405a8167000618042fe8177054e1a941d1822f0b6a137c1fc81dd02763a620cbc5eb17f2173421b40b582ce000c30085fd00121a7c0cb8025011e020c042819b0476052437c85cf0b961d7c00b821d225602d20cbc167004e10242fe800300121a7c30182130bd62fe40cf85cd066206bc90d819682cf000c30085fd043e10547fc8025044216742f482d70456008c11b8167065a0c64269879082cf008c20a835f010249f40b342378046180c7f290c702cf030c2e381668457087c20a8025081208ac88784f70a6a0b82115c21f082a0094110859d0c02000c16b8ff90c9e0cb411590630b1e0c62115c2210b9e087c20a80250c02000c16b859d0a52102430185cd035d088610f8ff9000618042fe80090b5208ac275906304261aac2f5421f804e0094047927d081e454435980030c06087c2e685cf084a0e1c84684371d96060e116818306a249b210fc6010bfa00242f585a902ee0c4a109c5cb0add084613486290019016e2d7805a83df132418541df8c4e407a0e9c50917d5061e26a8186829f173c06a40b38de23dc40328ff302a60e4449d89ef06963fdc500864313fe015e02b877480d70ec40af86ed0166074c03540b38dda0ec40af80b3029e074e2dc8205054d02ce30188d91fea01940af82bb13ea02cc06189ed0d6a27fc243824f1a8d01ae46c919902be01ac0e982bd0da5074e2f486ed02be42bc14d80190cae1a5a035c6ed03ea07b41e7806b0b11073e8ae83630ea21de41c741c588823d820c6c659245903a6074824900f50386928835e8103193c238835e80b7016c1378080806f36d40704031806e00c4654418588a629f20b3c1ab00c9046e2a1853d1521021e0e782ff03a5010e021808702ce046a0bbc5e90bfa) (q (ReplayFast.packedGroup 6 0x614147863f143e32b4908403ba16a465a000c053001205dc1d1800121a6014c31b80090dd205fa000c001011e00fc029863b00fa3fd409e85530d321a3c0e181bb234a00ec177835f01c2010c031880113e227ec4fc89ff1402076c4fe4043837a06aa01dc199000300fc0298637074601f410e812700020c4401d8043028602cc1cd4043824e08741d190d30b6e14042e48ad503360404020827500d20cf201dc3a3024e000410e803f00a61a842db8ad500820162000c053001205dc374805305de4a6c2818127043a055c01f863b074601f47fa819d0086079486985010342102c0b98097007637e47528ed71d0a0004734403b81e200ec6ce8def1bce028c6f540f19b6e3aac7458e6f014712ec1b18a62807716bc01d8dad1b8a00046d4403b81e200ea04bcdfd1daa3b847368ea9012e3a22021c03f06b6087409e8ff500fa0e8c029863b024e147c8b481bb028e140c392830f00860d0430684bf021100fe1d1803f00bf049c2bb818b014500fe02983a3011e00fc350805f03a900fe0478053007e017e1838024807f0e8c01f84110c1100fe1d181d51fea00fc8cb805f01dd00fe1d181d50a3e3fd409e861b13ea2a14535803f150501f603e8052807305b401c419782da1c1202fc05f003d063e0c78ecf03ae3b820c7c18f1d66114475b418f889a1b4202fc55323ae415402f4173a0ca465a0b0c8ff059227fa0a1c173029201040a1413987461562029c3a30046156201ec81700a600f46ea411781de0d5a086c6e31196085409f834d021a045c3e7857f0a3e04e44818ff500ca417429388f911fa19b43cc41398afe147c3218c2b05ea149447c806511fa063c23041178dc6065a086c6e3032e23cc0e28903027223f4336810d0a3e0c7410a80090f023e3c08b815f0702202437485e90dfe1aac0cf86170c9d04e6479810d0a4623d2086c34d027e487c81d816107021f3c0868138838b190c1a682151856494c47c80650266071447e8525243e40ec1c087cf02731da43fb8138838b0d349298065042a190c61588f9031e15440e8851923ca071424888fb0cd640ea0e8c2150cf223c41c29032838b494c0328551031e14648f2849111f6107427686870f121eea067c0cf0389073e33b85a882db0ca42b8856b091e122c54540cf819e05b479c41c5838a3cda041c08501061ca421041bd81fe07e2030c6c900c21d8200cc00f003219a201dc03b1b723e7a0dcc15f027506be24685f30dde04ea0bac1750ca9061e032820d041623ca036c06d0d8a376425c8dd28007000c0c3417f800605fa09ac0030269040600181008087000c0214177800605da0a1c0030285019e00180668357000c40341a9800606f20d1c0030b35068600182b6833f000c330419b800608c20a3c003028d064e0018202830b000c0d04007800606dc3ec81bf000d00f6262803c82cf27cc83989fe82b70b24481411580ca1f9c08a41599d56354422d8e9c829f17d40ff828d02cd04e61938423059a18ac028411786a62b42088c6370b5101561f8805481df27d40ad81b902b6101c0778a8511ea253c541807905ee0d64529410f8292005a077c22702b503ae931806481731bbc09c40b18356045a016c0230059024e2f9813a81231ba47c040779aa6069474e4073a216020202cc003093100061b185af0d1217041c787770ef21e8439e828b00023e7a028c31900160c52025c5f32236197201ec4c31bb100d60c28064805f145c23b400b9ff2002c01a80768017014402c800b009600bc03984c90b622ea201ac00b00e6014402c86850c1e3fe401e800b00e6014402c830506063f6c2d580351aed01de0118f38806b1a140d28035039e01dc1f080530b3e3c940e98e7480ef1124048405d8a26283a028c30500a23fe479d405180460c147b28305001601cc02c85ad01de014432881a51fb63652028c09306060c140058073009601641f2802f01de08cc029859f021e01443c5879501621c4473d8fdb03a6365403b8f4a80a3000c2d683e50ff23fc402e845b1eaa01447a5409380060c0c182800b00e6012c02c85ad07ca00bc077896b00a6167c0498f4b03a639ec05887170f1604447f881a51eaa01460288554816317041b187a10eba0a1c168829f063a099476f80b91cb9024e005807301de16b44b58303060a012c02c802f00ba1e5438e8111034a3f6c2aa405985fa0c1478f809305fa3fe4005807300963c3426480588127008c17e8f1c80b3310401cc60f005e00e40f78fd30cfe19f402c878a8097008c8a88d2122a20bf4680807322a2008c00582fd060a0c0c04981590c1e16ac342803d009602c465781a5006a073c2638ce11a1a074c07580911a0d02c634285ab12c249ec25a86af194a075401a89cd196a11442088cb08097002c0ac80730c1e1a1401e809322a2064c0ce81a9104e012c4b0927b096a02c4673403d807a132401c404b904e33840a7804b1a0d064e0ac868500e6454400583090336186467083630325066e0ac86850b5601cc307809322a2258493d8619096a02c43198ce70fd61f746f4825b19c505668a883051a45024e039915100160c146918d1d09822f940588cb30c32339201ac035034a0802039d15105d633ec7fc807305d63bb2039c00b005e01cc17583051dea0bf477484c90d0a00e42cc815880e70bac0118ef280b3) (ReplayFast.packedGroup 6 0xba016c08f080e17d42838415007605bc38a80230012005c00584171f7e1ba404287f305de0c0401687190e9217b2016c16f010a008402383b30216077c0164047813602f4058403b833200ec37486f10c0a1afc2fa8009004a141c1f1901f021e01f43d68ea70a5a0452020c415004900ee01180331f7d00a61d087470311007e00b8227003e27fc00b8407127600a44f7813f14020d2c371803b14060004032905d13f2005c00f85c3073e18ec03585588077007c4ff8017080e24ec500802913de190c1a5867b24c6015c0324029802e101c0fe401f801200a400f402d83ea0afa014c01710ea005c37884070052251c1c8802c8053005c378802912020b141c88a4b005b43140f4814e8053005c203802911fe054c0294029802e0b1403c80291492054c17b8a3e805300a400b86f108fe06e2014c0170de206e400b8029072a16e4359860305de1562014c01700522a840b2815314b900a603c801702a6057c37883910362101c0478603001a0a3c0e7817a803f005c075819d0186005c2038029003e2564465894b12ae251c0c086e3005a2544066872b0f9e1fdc077867501ce0e0413d86b3036649ba016c48b220d007e00b86f1003e122c0dc401f8052005c203808f003e00b447f810d011223ba016c079002e101c04786f102be008c016854701de32cc22d8d20803f005c2038047011e24045338a8d00f20334012818107560d04938801e8053089c00b401f832e125200bc15f00fa11fc00b800100ca180c00f81a7082200a480f826909260034012917906be00ec247848b01de01a42f3811b01e6059a014c15f232e01f400f80290067105c0124029882e031a00fc15f002e1ba48cb801f001201f409684170c46009407f86fe803f465c03e8603002e00047ca80290bb203bc0618411003d00a68cb80170dd200240af92b70cde1aea00bc07d006603640198041129a29dc00b8a790c5a23cc10c853700ea019409b8a5f0052069c296863f02e900a69198c2b0052294203ac03314f2005c020894d043a29dc09380750ec6069a03ac8f304320652020c03314ee005c53c862d13e601f423f835500ea063453a4033802e01f40198a0114060104142893b0166280c316807d08fe0632020c62d11b2085c03a816108ce14dc92b89f10f9e1fdc21189ef0a5a18fc32a4033859200cc00b8083008218b4465835100fa11fc03a818d02c101d6247807c808300cc1a88083002e0104068927d0d960582020c07d016600cc1a882c90106005c2bd821b01ba30ac014c63f0a59005e06a80a3002e0d44019401781aa025401480410292028c1a0812f204e05841dd815f232e04b4370800900ea005c032407591b204bc0bc807503c203ba051c04101aa00a404a807d08fe028c5008a03019202e403240c99406033c4fd88d9042e01f423f927d025205848e580c90c560d6c27340cf829243cc7c9910f019e27f2051c0290082052406a80950066020c16480a311f643cc7c9910f11fa033e248840f036a447403240a3859201f423f927d02c2086c3f791cb00ca488c31581330145010606a86e1005201f423f81a701a2010401980cf24fa0582067c21b2429010602080d501a2069c3708029012a01f423f88d91402280c4fd8217019e019493e812902c2472c2c192230c561f3c1c087690c8e0142067c07d08fe033a020c1a701aa00a404a807d08fe010403280df140602e63f781d902c21e1424680b90ef603bc4fb849713f9037e03e80830592037c0ec81610f0a123405c877b01de23dc24b88fc81a327bc16488ee808301f48cb800902520874238831f1a06103c3068f950a6a435406892bf0d7e1b1c09a80410555037e03e847f01061fbc032812901c10356014809500fa11fc53b88f301aa49f40948a750432037c0d3881114e2038620b847081bf0874094876281ab01f406a80d9891e29d206ac18700ca27cc53c8a770052025403e847f232e057c85b87cb0f7a035403a827b102229c424586b101de29b4012849714e643cc850849d0a52031a06ac07d00ca29e453b86dd11e6122c077867314d9033e3f780b3891e0582051c381070a014416c88f08107056c53c403392020b2453b402980fa123c142808f012a11fc8cb800902be180c302840d08220094005801306be073c887812d012e00a407f81a30066436c277407d80fa008c0f886ef0102008c0f886ef0dd2465c0af911b0942441c82a8479081e102455d802505c6002c38a808301460254059882301be201426b40b3a32e11e482a8abb0e5e1282041c0d90dde020c2b380a38c72004a041c1a91ed501f60af919701061c541a0802303e21d6437486ef014602cc4f98a0313fe1fbc03285a70682280c4f987ef00ca280449d807d06bd02ce051808300161b0c71140a38106023c1ad80830682008c0f886ef07ee057c8cb8715081e13ec04b8507001609a41ed409793e6236450089ff13f6085c4084083a32e00240af8023028200940478507082a025c0d392bd01aa09a47828e051df2020c8df826d1dfa3dda04bc025011e0214011919707ee057c28380090e5e0b7413a85a90522419203ed21d254a4832034c63b0025018e067811680a7043447740439b3e1324716403f84ee09cc6cd403b8702098c37490b5000a0004007801b007617b403285590c5618ec0e7927d012a))) (q (q (ReplayFast.packedGroup 6 0x3b2a015c02b0146369a015c02b04d64922015c0431c2900a62ed8f28804f0c04000401da492186c3ff40178186492401a8d58802b101c1aa894e801f289448680ef002a3b2c2478b11002e01e44a7840715be003c05f4017962603bc765848f16221b8c2458b012136243200ac01708fe24340138b01003a49f4512894f01de01e409d85f5148e17c444f85a900522afc3cb80150381009e00b81af003b11fc0498094802f2894077890d002e023c312894e802f1bbc3748b110de22b7c4868217001e289458986490f0a1f4c36d90610ca6147c00e400f944a0d44589400d8822001e005801f00020c0417f87f28003002c00380010186003420a84090822003c1f8808b003e3b2c011800904ca0cac0258081258a1bbc26c815d07b1003e0068411082a001c061800b00020054045400d800e030c011801f004e1564009807f0ace123c7fb927d107a0a92003c007218e0034047800b0046067400f90ef001e3b2c6ac8dfb1dba0104679400f8046007c23f841104f1001e863800d0016008c000801f068202b4877800f08fe001a007d0ef00123b2c39291a500de00ac02682ca801b431c0068163068200ec0b581fb024e49f4005803f0182027c3758801002d00362d3821d00be066c902805e8003007c00585f50e2a008c0168001001e18140068037218e14847bf8411004e00e42d3835e8073148400f83310dfe00e42b9821d24ba019c03f4037801e0004011801f0822009c2ac848f0026159c03f400d801e000400580230bea007c15d82bd001a10440fa81ed004e431429080450ab200da022c15909fd003e011801f1d961d641fb83670102446c82a910b08f23f7c02e4001801e12ac2fa8715026201142088605001600b42fa8715003e00240618725234a000423680ff17c6103492e86ff09f6073c38f85d70ce2175423284cf07b9011623f800b005a17d41a08f7f018e07b4206910f0b1a200404b400f8046007c76583f70eb20d9c039801f00461d641fb83671d96003c0288044801f007c011875907ee0d9c765800f008b4154040400f8012003c02285a880a3027415a801f0b9e175c2ec805508f23b2c1fb83670101003e07c809d056a00248e8800f17c6030c7b581cf00a1003e007826122f2094c863835e80ab181437f91a501fd01162ce91b723a23dfc0fa8680804f0024011862b008a0004005830100ca015417783070c12044431d916d082e123c0c2855f004e18fc02b85090ba229f45428cad1505015e294880080ab0c0418380b0808b0bbc0118301060e002c03583b3008a18142ff871f096a01546f88db11aa601dc7758c091d710156011805700aa367202bc0230c362e8202acdef1bfe37e46f58d370b5a116c07b81a501690116005842a80833ec438580ba8073175c05240378f6a045200ac26723020052017c7b1105602da013c8d900ca27fc08c80270dc62802013c9ff13ea121c107801f0a3e16043e887131c1e27dc2458eca803b049c00c400780f60f4c0a880e3019603a438987d10f0643ac4d88a74800b041c0df80050822027c093847f038e07241e480230c0a0f3c0314005826600740028027024e0d7a002c1c7000a06fc88781550336001a013c1c7037e431200ec1b7037e064c17682b1038e00140e4801d000e027c04e806f075e0ee200ec0470831006600e80270012087400c803f0e9e040c27e8763005e18ac01b81fb028a05ac0a5849b094e0c5c1d6826909c601b415c80fc806f002401f821d00320342017c009007e087400c810300b200dc013801f0012087400c803f02061d8c0a2816b0296129c18b83ad0082105c20784e300da1a2c75f802f160100de04d8009007e087400c874f09fa1d8c18081a700e9009e10e80190ec609a404d8179003e002401f821d0032040c180874f23b6002c1c0819d094a015c0138645007200da01fc21d00321d8c93e819d010a40040bc804506ba007c02a85c9024a026c3a591db009a0e04180802704d200f427483650c8a00e6038866302fa05a401c803e80ab02140bc821d06ba011480080190ec649f40308055039a0e8c18080cf004609a41c0801f02f20d040ab805b23c202e2030c08502f20d74238821d008a00643b1927d039609a403080010aba01f40448801241901f661a82570a21018610e808508e205e400c804d019e072c28f801f06ba0d0402290012122004493e8157096a15442ad807d0c560bbc06a80d9101e11fc24385f900c20dec27a80d681b32a6454f801f21ed03565358a7714ea29c42438578819f02140bc835d11e6021406781788033002400c40cf86b649f406740d180b2040a067c01f068223fc480874d11dd016e7168d231eca016c72e40cd8852157203fc6af01ca187454340458016011200ec00b0281006e00d801c806f3f0401b4017802e01fa064c0ef071100fe01f8fd0817b02a496f40b788d202da05cc1510b2218b406d4045808a0092053c5170056029c3b040b38bea17cc41a8a4c815f0e0c0f140a7814e15ca055c3c101dd028e016908c812b142c4194089803e3a9a041c009015e4b7a03ec4e50e0e014203ac01f1d2d01be1f68080807701bc133832f007501ae00f80b0808f011c65c84110186155c02940699ec23d8c2d580aa80af011c20880c3039643c4029c01f01023b2a023c00908221024026825b0e4a) (ReplayFast.packedGroup 5 0x94019802d006e0202002c4170031000e0028011000a000c9024005802e001400080168033060c0164017809e0662008c0390185003e04a802b24d9002624580410012003c93e80110046005c1a08407004e424461692df0812004c00c8567015e00f43294017801e00440bc4009801e004400e85f30036004400780850012007c20a80270026005a004c5f302d605c400480ed0016007c0ab8023033a3b746d98415004e386475a92490225007612c840f185900662d3803f00320334022400f8022008c0cc8341004e0084005835f21ce00a4009802f003a00d401d800f0a3e072c353801f021100ee0cc80270052004c011802106be002c017801d006a0044033800e806b17cc00892c521de1bbc8a781ed25be1594002842700d500760cc80290016008c0138011003e0072017c5f300a100a6011819900420d7c047800b004e00440168409008e30b40258425194e07d40f681fb0d72163414a85bd084e00bc014855d0272157a014c08703ba00a2017c023081200840cc835f185a012c06985f307e2016c16d83f700b900a67148f6100863642010c0230f55003e01e80af001d004600880930dd21bbc0108567005e012401a86f1004617cc00d802d1b223d8422a80ef129e40b406489771a3e01e40464021804217cc00d80548043024c37886ef006a004411480570dd21af401680d325be2ed421480290a5e1a4478d4011806a015c04986f10dd21bbc2f9802d009a004401080d300b64b7c1ff80a9085204cc0118c5700b200ec03a40598aba0bb4005830701f601a2026c5f30036018a024c5f30036026402482a902423e8a01ac5f3006a01342048058809b00d409583f2806b024c37786e90256049c2f9801b006a031402f4035824e159c026803480bf024c37786e90de2015c09581270d7a17cc00d802d00ca01bc036805f00520bec030837a80db17cc00d80930dde1ba409380230782019403786f100ae1afc87c802d00da017a037c127005e0644026c04d0852020a036c127005204bc3cd800f18ae0e9a02fc02301563aa202bc0930de21ba435e85f3003601b409383a5023a017c09582f300c2015c05e837e80db0bfc2f9801b205a0092035c0a10529001600f80c3000a011c0e580271b6a008c009800f001a063a033c0130acd002600480a680c700243ec406180120daa02fc0090fa90176004814c80b70024341405980121a8a02bc0090a2d0156004812280a30024354404d8012047a022c0090c29010e22a81ac8083008c048403b902a0da424389768073023c042821d082e00b401b8009010217cc20781050d0500de93e808e806b0efc2b1402d803e)) (q (ReplayFast.packedGroup 2 0x240294007800e0012006c003004600346798ec31ab237ec76e83e70b5e01e407a400d806237ea002c025082e00040018023003e10ec004802d000a0f449368075002a08b2002c009004a00dc002807480030024000800d0021000601680810dde004493e858d044e07ac1af813b0d9e02cc34d80008023) (ReplayFast.packedGroup 1 0x50002079c047800924fa002c0138415082e004c007802c80030014003800b003e00040018023082210ec00883bf001a253a008c0070822))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25101 : (runProg 6 (evenMask 217) (s25101,get4 s25101 0) p25101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h86 h88 h90 h100 h102 h108 h116 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25101 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1798 100),(R Z6359 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R Z7214 u88 88),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R Z165 u36 36),(R (R (R Z4306 u22 22) u86 86) u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1023,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1023,Z1023⟩,⟨Z2032,Z6648,Z2032,Z2032⟩,⟨Z3190,(R Z7491 u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4797 u22 22) u72 72) u86 86) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1327 90),(R Z5789 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2300,(R (R Z6834 u44 44) u108 108),Z2300,Z2300⟩,⟨Z3325,Z7665,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),(R Z5034 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨Z2478,(R (R Z7011 u44 44) u108 108),Z2478,Z2478⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4052,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z5267 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,(R (R Z6430 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u113 Z2953 113),Z7270,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4600 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,(R (R Z5414 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2113,Z6710,Z2113,Z2113⟩,⟨Z3220,(R Z7514 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u90 Z491 90),(R Z4883 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1355,(R Z5810 u102 102),Z1355,Z1355⟩,⟨Z2349,(R (R Z6876 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3434,(R (R Z7736 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z682,(R (R Z5080 u22 22) u86 86),Z682,Z682⟩,⟨Z1542,(R Z6114 u88 88),Z1542,Z1542⟩,⟨(R u113 Z2536 113),Z7051,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5315 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1930,(R (R Z6515 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u63 Z3024 63),(R Z7316 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4696,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1181,(R (R Z5623 u102 102) u124 124),Z1181,Z1181⟩,⟨Z2146,(R (R Z6743 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u127 Z3250 127),(R Z7539 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4928 u84 84) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,Z5834,Z1394,Z1394⟩,⟨Z2365,Z6915,Z2365,Z2365⟩,⟨Z3496,(R (R Z7798 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z710,(R Z5157 u102 102),Z710,Z710⟩,⟨Z1629,Z6200,Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4266 u22 22) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,(R (R (R Z5354 u22 22) u86 86) u102 102),Z960,Z960⟩,⟨Z1977,(R (R Z6582 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u63 Z3127 63),(R Z7399 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z369,(R (R (R Z4775 u72 72) u84 84) u102 102),Z369,Z369⟩,⟨(R u90 Z1268 90),(R Z5720 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2184 u108 108),Z6783,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7562 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4989 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R (R Z5935 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2397,Z6961,Z2397,Z2397⟩,⟨Z3557,(R (R Z7844 u44 44) u108 108),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z732 15),(R Z5176 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6287,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2776 u22 22) u56 56),Z7181,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z5236 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6378 u88 88),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2912,Z7238,Z2912,Z2912⟩⟩,⟨⟨Z194,(R Z4336 u102 102),Z194,Z194⟩,⟨(R Z1046 u22 22),(R (R Z5390 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2061 100),Z6668,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3197,(R Z7497 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4855 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1331 90),(R (R Z5794 u102 102) u124 124),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2326,Z6841,Z2326,Z2326⟩,⟨Z3372,(R (R Z7680 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z645 79),Z5043,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z6078,Z1516,Z1516⟩,⟨(R Z2503 u108 108),(R (R Z7017 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4060 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z810 u72 72),(R (R Z5281 u84 84) u102 102),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1912,Z6454,Z1912,Z1912⟩,⟨Z2961,(R (R Z7283 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),(R Z4618 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,Z5453,Z1142,Z1142⟩,⟨Z2122,(R Z6717 u88 88),Z2122,Z2122⟩,⟨Z3225,(R Z7518 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z498,(R Z4890 u72 72),Z498,Z498⟩,⟨Z1366,Z5817,Z1366,Z1366⟩,⟨Z2353,(R Z6887 u88 88),Z2353,Z2353⟩,⟨Z3454,Z7746,Z3454,Z3454⟩⟩,⟨⟨Z690,(R (R Z5084 u22 22) u86 86),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6138,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z7068 u88 88),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z5323 u22 22) u86 86),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1934,Z6539,Z1934,Z1934⟩,⟨(R u127 Z3056 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R (R Z4734 u72 72) u84 84),Z300,Z300⟩,⟨Z1199,(R Z5636 u124 124),Z1199,Z1199⟩,⟨Z2156,(R (R Z6759 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u127 Z3254 127),(R Z7545 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4939 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1402,(R Z5841 u124 124),Z1402,Z1402⟩,⟨Z2375,(R Z6932 u88 88),Z2375,Z2375⟩,⟨Z3510,(R (R Z7810 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z715,(R Z5161 u102 102),Z715,Z715⟩,⟨(R Z1653 u88 88),(R (R Z6216 u44 44) u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2727 113),Z7129,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4272 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5362 u22 22) u86 86),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2004,Z6607,Z2004,Z2004⟩,⟨(R u127 Z3151 127),(R Z7405 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z377,(R (R (R Z4782 u72 72) u84 84) u124 124),Z377,Z377⟩,⟨(R u90 Z1315 90),Z5725,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2188 u108 108),(R Z6793 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7583 u44 44) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z594,Z5008,Z594,Z594⟩,⟨Z1456,Z5999,Z1456,Z1456⟩,⟨Z2401,(R (R Z6977 u44 44) u108 108),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u79 Z742 79),Z5183,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1734 u36 36),Z6302,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 Z2781 120),Z7194,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3910 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z5247 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u49 Z2927 49),Z7249,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4470,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1065,(R (R Z5399 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2083,(R (R Z6676 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3211,(R Z7503 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4872 u72 72) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1335 90),(R Z5798 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2338,Z6856,Z2338,Z2338⟩,⟨Z3380,Z7696,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5064 u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),(R (R Z6084 u44 44) u108 108),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2510 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5294 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z6476 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2989 u26 26),(R Z7293 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z258,Z4634,Z258,Z258⟩,⟨Z1154,Z5499,Z1154,Z1154⟩,⟨Z2134,Z6724,Z2134,Z2134⟩,⟨(R u63 Z3233 63),(R Z7523 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4909,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1376,Z5823,Z1376,Z1376⟩,⟨Z2357,(R (R Z6896 u44 44) u108 108),Z2357,Z2357⟩,⟨Z3463,Z7752,Z3463,Z3463⟩⟩,⟨⟨Z695,Z5115,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6151 u44 44) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z7085 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z925,(R (R Z5341 u22 22) u86 86),Z925,Z925⟩,⟨Z1938,(R (R Z6551 u44 44) u108 108),Z1938,Z1938⟩,⟨Z3075,(R (R Z7357 u44 44) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z340 79),(R Z4747 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),Z5659,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2169,Z6766,Z2169,Z2169⟩,⟨(R u127 Z3258 127),(R Z7551 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4944 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,Z5853,Z1412,Z1412⟩,⟨Z2381,(R Z6948 u88 88),Z2381,Z2381⟩,⟨Z3522,(R (R Z7823 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z720,Z5166,Z720,Z720⟩,⟨(R Z1657 u88 88),Z6236,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),Z7150,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4282 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z975,(R (R Z5367 u22 22) u86 86),Z975,Z975⟩,⟨Z2019,(R (R Z6612 u44 44) u108 108),Z2019,Z2019⟩,⟨(R u127 Z3162 127),Z7412,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1319 90),(R Z5730 u124 124),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2229,(R Z6799 u88 88),Z2229,Z2229⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z7623 u44 44) u108 108),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z608,(R Z5022 u102 102),Z608,Z608⟩,⟨Z1471,Z6030,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6990,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3593⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1753 100),Z6328,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z7205 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3986 u22 22) u72 72) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R Z5259 u84 84) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6408,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2943 113),Z7256,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4546 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z5404 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,(R (R Z6686 u44 44) u108 108),Z2107,Z2107⟩,⟨Z3215,(R Z7508 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z485 u26 26),(R Z4878 u72 72),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1339 90),(R Z5803 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2344,Z6865,Z2344,Z2344⟩,⟨Z3417,Z7717,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5075 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1533 90),Z6098,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2518 49),Z7036,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5299 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1926,Z6494,Z1926,Z1926⟩,⟨(R u90 Z3001 90),(R Z7309 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z272 u22 22),Z4658,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1176 u88 88),Z5601,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,Z6731,Z2142,Z2142⟩,⟨(R u63 Z3242 63),(R Z7529 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z512,Z4920,Z512,Z512⟩,⟨Z1389,Z5828,Z1389,Z1389⟩,⟨Z2361,Z6907,Z2361,Z2361⟩,⟨Z3489,(R (R Z7761 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z704,Z5134,Z704,Z704⟩,⟨Z1606,Z6176,Z1606,Z1606⟩,⟨(R u49 Z2609 49),(R Z7094 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4256 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z5348 u22 22) u86 86),Z936,Z936⟩,⟨Z1942,Z6563,Z1942,Z1942⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z7378 u44 44) u108 108),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z4768 u22 22) u72 72) u84 84) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),Z5694,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2179,(R (R Z6774 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u127 Z3263 127),(R Z7556 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z568,(R (R (R Z4950 u22 22) u86 86) u124 124),Z568,Z568⟩,⟨(R u90 Z1421 90),(R Z5864 u124 124),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2390,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2390,Z2390⟩,⟨Z3542,Z7832,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z726 15),Z5171,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩⟩,⟨⟨⟨Z158,(R (R Z4290 u22 22) u86 86),Z158,Z158⟩,⟨Z984,(R (R Z5372 u22 22) u86 86),Z984,Z984⟩,⟨Z2027,Z6628,Z2027,Z2027⟩,⟨(R u127 Z3166 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4792 u22 22) u72 72) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1323 90),Z5737,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2238 u108 108),Z6808,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,Z7645,Z3320,Z3320⟩⟩,⟨⟨(R Z615 u108 108),(R Z5028 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1495,Z6052,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6997,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3602⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5201 u22 22) u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1785,Z6342,Z1785,Z1785⟩,⟨(R u127 Z2847 127),(R Z7209 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1800 100),(R Z6362 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u120 (R u116 Z2897 116) 120),Z7225,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R u100 Z176 100),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1037,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1037,Z1037⟩,⟨Z2034,(R (R Z6654 u44 44) u108 108),Z2034,Z2034⟩,⟨Z3194,(R Z7494 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1328 90),(R Z5790 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2312,Z6835,Z2312,Z2312⟩,⟨Z3326,(R (R Z7668 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),Z5035,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z6063,Z1503,Z1503⟩,⟨(R Z2479 u44 44),Z7012,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4057 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z790 79),(R (R Z5277 u84 84) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1896,(R (R Z6432 u44 44) u108 108),Z1896,Z1896⟩,⟨(R u113 Z2955 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4606 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1135,Z1135⟩,⟨Z2115,Z6712,Z2115,Z2115⟩,⟨Z3222,(R Z7515 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u90 Z495 90),(R Z4885 u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1356,(R (R Z5812 u102 102) u124 124),Z1356,Z1356⟩,⟨Z2350,(R (R Z6877 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3437,Z7741,Z3437,Z3437⟩⟩,⟨⟨Z685,(R (R Z5081 u22 22) u86 86),Z685,Z685⟩,⟨(R u90 Z1545 90),Z6122,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2537 113),(R Z7054 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4158,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u22 22),(R (R Z5316 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1931,(R (R Z6516 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u63 Z3025 63),(R Z7319 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4706,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1187,Z5626,Z1187,Z1187⟩,⟨Z2153,Z6744,Z2153,Z2153⟩,⟨(R u127 Z3251 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4930 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,(R Z5837 u124 124),Z1399,Z1399⟩,⟨Z2366,(R Z6918 u88 88),Z2366,Z2366⟩,⟨Z3498,Z7799,Z3498,Z3498⟩⟩,⟨⟨Z712,(R Z5158 u102 102),Z712,Z712⟩,⟨Z1630,Z6204,Z1630,Z1630⟩,⟨(R u49 Z2713 49),Z7121,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4268 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z964 u84 84),(R (R Z5356 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1978,(R (R Z6583 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u63 Z3128 63),(R Z7400 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z372,(R (R Z4776 u72 72) u84 84),Z372,Z372⟩,⟨Z1274,(R Z5721 u102 102),Z1274,Z1274⟩,⟨(R Z2185 u108 108),Z6785,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3270 63),(R Z7563 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4991,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,Z5962,Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z6972,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3559,(R (R Z7845 u44 44) u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z734 15),Z5177,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6294 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2777 u22 22) u56 56),(R (R Z7183 u44 44) u108 108),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z5238 u84 84) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1848 100),(R (R (R Z6381 u44 44) u88 88) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2917 49),Z7241,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4426,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),(R (R Z5393 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6670,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨Z3200,(R Z7499 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z455,(R (R Z4868 u72 72) u102 102),Z455,Z455⟩,⟨(R u90 Z1332 90),(R Z5795 u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2327,(R (R Z6843 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3375,Z7690,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6080,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2504,Z7018,Z2504,Z2504⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4070,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R (R Z5283 u84 84) u102 102) u124 124),Z811,Z811⟩,⟨Z1917,Z6462,Z1917,Z1917⟩,⟨Z2965,(R (R Z7285 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z244,Z4622,Z244,Z244⟩,⟨Z1145,Z5457,Z1145,Z1145⟩,⟨Z2130,Z6719,Z2130,Z2130⟩,⟨Z3226,(R Z7520 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4899 u72 72) u124 124),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1369,Z5818,Z1369,Z1369⟩,⟨Z2354,Z6888,Z2354,Z2354⟩,⟨Z3456,Z7747,Z3456,Z3456⟩⟩,⟨⟨Z691,(R (R (R Z5086 u22 22) u86 86) u124 124),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6139,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z7075,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4186,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R (R Z5325 u22 22) u86 86) u124 124),Z917,Z917⟩,⟨Z1935,Z6540,Z1935,Z1935⟩,⟨(R u127 Z3057 127),Z7343,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1204 u22 22) u56 56),Z5639,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R Z2158 u44 44),Z6760,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3255 127),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4940 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1403,Z5842,Z1403,Z1403⟩,⟨Z2377,Z6939,Z2377,Z2377⟩,⟨Z3517,(R (R Z7811 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z717,(R (R Z5163 u102 102) u124 124),Z717,Z717⟩,⟨(R Z1654 u88 88),Z6228,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2731 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z971,(R (R (R Z5364 u22 22) u86 86) u102 102),Z971,Z971⟩,⟨Z2007,Z6608,Z2007,Z2007⟩,⟨(R u127 Z3152 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z378,(R (R Z4783 u72 72) u84 84),Z378,Z378⟩,⟨(R u90 Z1316 90),Z5726,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2204,(R Z6794 u88 88),Z2204,Z2204⟩,⟨(R u127 Z3293 127),Z7591,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z599,(R Z5010 u124 124),Z599,Z599⟩,⟨Z1464,(R (R Z6010 u44 44) u108 108),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6980,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3579⟩,⟨⟨(R u79 Z743 79),Z5189,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u36 36),Z6306,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z7202 u88 88),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3911 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z5251 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1857 100),(R Z6394 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2930 49),Z7250,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4522,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1069,(R (R (R Z5401 u22 22) u86 86) u124 124),Z1069,Z1069⟩,⟨Z2084,(R (R Z6682 u44 44) u108 108),Z2084,Z2084⟩,⟨Z3212,(R Z7504 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z481,(R (R (R Z4874 u72 72) u102 102) u124 124),Z481,Z481⟩,⟨(R u90 Z1336 90),(R (R Z5800 u102 102) u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2339,(R (R Z6858 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3395,Z7705,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),(R Z5066 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,Z6094,Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5296 u84 84) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),Z6478,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2990 u26 26),Z7296,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z262,Z4636,Z262,Z262⟩,⟨Z1167,Z5587,Z1167,Z1167⟩,⟨Z2135,(R (R Z6726 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u63 Z3235 63),(R Z7524 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4910,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1377,Z5824,Z1377,Z1377⟩,⟨Z2358,Z6899,Z2358,Z2358⟩,⟨Z3465,Z7753,Z3465,Z3465⟩⟩,⟨⟨Z696,(R Z5118 u102 102),Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6152 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R (R Z5343 u22 22) u86 86) u102 102),Z926,Z926⟩,⟨Z1939,(R (R Z6552 u44 44) u108 108),Z1939,Z1939⟩,⟨Z3084,Z7360,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4751 u72 72) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1257 u26 26),Z5683,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2170,Z6768,Z2170,Z2170⟩,⟨(R u127 Z3259 127),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4945 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,Z5856,Z1413,Z1413⟩,⟨Z2384,(R Z6949 u88 88),Z2384,Z2384⟩,⟨Z3524,(R (R Z7825 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z721,Z5167,Z721,Z721⟩,⟨Z1659,Z6255,Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4284 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z976,(R (R Z5368 u22 22) u86 86),Z976,Z976⟩,⟨Z2022,Z6615,Z2022,Z2022⟩,⟨(R u127 Z3163 127),Z7436,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1320 90),Z5731,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3300 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z612,(R Z5024 u102 102),Z612,Z612⟩,⟨Z1481,Z6031,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6993,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3595⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z6330 u44 44) u108 108),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z7206 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3988 u22 22) u72 72) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z5261 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R (R Z7260 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4550,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z5408 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,(R (R Z6687 u44 44) u108 108),Z2108,Z2108⟩,⟨Z3217,(R Z7510 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z486,(R Z4879 u72 72),Z486,Z486⟩,⟨(R u90 Z1340 90),(R Z5806 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2345,Z6867,Z2345,Z2345⟩,⟨Z3418,(R (R Z7723 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z669,(R (R Z5076 u22 22) u86 86),Z669,Z669⟩,⟨Z1536,Z6100,Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z7037,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4128 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5303 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1927,Z6510,Z1927,Z1927⟩,⟨(R u90 Z3010 90),(R Z7310 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z273 u22 22),Z4678,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1177 u88 88),(R Z5606 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,(R Z6734 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3247 63),(R Z7530 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1390,(R Z5830 u124 124),Z1390,Z1390⟩,⟨Z2362,Z6909,Z2362,Z2362⟩,⟨Z3491,(R (R Z7762 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z706,(R Z5139 u102 102),Z706,Z706⟩,⟨Z1617,(R Z6178 u88 88),Z1617,Z1617⟩,⟨(R u49 Z2610 49),Z7097,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4261 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z937,(R (R (R Z5350 u22 22) u86 86) u124 124),Z937,Z937⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,⟨(R (R Z3096 u44 44) u52 52),Z7381,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4771 u72 72) u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1264 90),Z5704,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2180,Z6775,Z2180,Z2180⟩,⟨Z3264,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z577,(R (R Z4951 u22 22) u86 86),Z577,Z577⟩,⟨(R u90 Z1423 90),Z5865,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2393,(R Z6955 u88 88),Z2393,Z2393⟩,⟨Z3547,(R (R Z7833 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z727 15),Z5172,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6274 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z7174 u88 88),Z2750,Z2750⟩,Z3810⟩⟩,⟨⟨⟨Z162,(R (R Z4294 u22 22) u86 86),Z162,Z162⟩,⟨Z987,(R (R (R Z5382 u22 22) u86 86) u102 102),Z987,Z987⟩,⟨Z2028,(R (R Z6634 u44 44) u108 108),Z2028,Z2028⟩,⟨Z3177,(R (R Z7482 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),Z5738,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2240 u108 108),(R (R Z6813 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3322,(R (R Z7647 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z616 u108 108),Z5030,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1496,Z6054,Z1496,Z1496⟩,⟨Z2454,Z6999,Z2454,Z2454⟩,Z3613⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),Z6346,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2852 127),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R Z5213 u84 84) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1817 u115 115),(R Z6368 u88 88),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u120 (R u116 Z2902 116) 120),Z7231,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4310 u22 22) u86 86),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1044 u22 22),(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2039,(R (R Z6655 u44 44) u108 108),Z2039,Z2039⟩,⟨Z3195,(R Z7495 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4850 u72 72) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1329 90),(R Z5791 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2318,Z6837,Z2318,Z2318⟩,⟨Z3327,Z7671,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z631 15),Z5036,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1504,Z6071,Z1504,Z1504⟩,⟨(R Z2501 u108 108),Z7014,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4058 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),(R (R Z5278 u84 84) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1897,Z6444,Z1897,Z1897⟩,⟨(R u113 Z2956 113),Z7276,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4608 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1136,Z5432,Z1136,Z1136⟩,⟨Z2116,Z6713,Z2116,Z2116⟩,⟨Z3223,(R Z7516 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z496,(R (R Z4887 u72 72) u124 124),Z496,Z496⟩,⟨Z1363,(R Z5813 u102 102),Z1363,Z1363⟩,⟨Z2351,Z6884,Z2351,Z2351⟩,⟨Z3451,(R (R Z7743 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z688,(R (R Z5082 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1550 u86 86),Z6126,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),Z7058,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4160,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z888 u26 26),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1932,Z6526,Z1932,Z1932⟩,⟨(R u63 Z3036 63),Z7321,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4714 u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1188,Z5627,Z1188,Z1188⟩,⟨Z2154,(R Z6750 u88 88),Z2154,Z2154⟩,⟨(R u127 Z3252 127),(R Z7542 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4935 u84 84) u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1400,Z5838,Z1400,Z1400⟩,⟨Z2367,Z6921,Z2367,Z2367⟩,⟨Z3500,Z7801,Z3500,Z3500⟩⟩,⟨⟨Z713,(R Z5159 u102 102),Z713,Z713⟩,⟨Z1631,Z6212,Z1631,Z1631⟩,⟨(R u49 Z2718 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4270 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z965 u84 84) u115 115),(R (R Z5359 u22 22) u86 86),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2001,(R (R Z6584 u44 44) u108 108),Z2001,Z2001⟩,⟨(R u63 Z3136 63),(R Z7401 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z374,(R (R Z4777 u72 72) u84 84),Z374,Z374⟩,⟨Z1280,(R (R Z5723 u102 102) u124 124),Z1280,Z1280⟩,⟨(R Z2186 u108 108),(R (R Z6788 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3271 63),(R Z7566 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z591 u44 44),Z5001,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1453,(R Z5974 u88 88),Z1453,Z1453⟩,⟨(R Z2399 u102 102),Z6974,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3560,(R (R Z7848 u44 44) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z737 15),Z5178,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨(R Z2778 u22 22),Z7184,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z5240 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u49 Z2920 49),(R (R Z7243 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4454,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1063,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1063,Z1063⟩,⟨(R u120 Z2064 120),(R (R Z6674 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3201,(R Z7501 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z459,(R (R Z4869 u72 72) u102 102),Z459,Z459⟩,⟨(R u90 Z1333 90),(R Z5796 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2328,Z6844,Z2328,Z2328⟩,⟨Z3376,(R (R Z7692 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z647 79),(R Z5061 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z6082 u44 44) u108 108),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2505 u108 108),Z7020,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4078,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5284 u84 84) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),Z6470,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2977,(R (R Z7286 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z247,Z4626,Z247,Z247⟩,⟨Z1150,(R Z5462 u124 124),Z1150,Z1150⟩,⟨Z2131,Z6720,Z2131,Z2131⟩,⟨Z3227,(R Z7521 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z500,(R (R Z4905 u22 22) u86 86),Z500,Z500⟩,⟨Z1371,Z5819,Z1371,Z1371⟩,⟨Z2355,Z6891,Z2355,Z2355⟩,⟨Z3458,(R (R Z7749 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z693,(R (R Z5087 u22 22) u86 86),Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6147,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z7082 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R (R Z5326 u22 22) u86 86),Z922,Z922⟩,⟨Z1936,Z6547,Z1936,Z1936⟩,⟨(R u127 Z3063 127),Z7345,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4740 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5643,Z1235,Z1235⟩,⟨Z2167,Z6764,Z2167,Z2167⟩,⟨(R u127 Z3256 127),(R Z7548 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4941 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,Z5843,Z1404,Z1404⟩,⟨Z2378,(R Z6946 u88 88),Z2378,Z2378⟩,⟨Z3519,Z7817,Z3519,Z3519⟩⟩,⟨⟨Z718,(R Z5164 u102 102),Z718,Z718⟩,⟨Z1655,Z6230,Z1655,Z1655⟩,⟨(R u113 Z2732 113),Z7135,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z972,(R (R Z5365 u22 22) u86 86),Z972,Z972⟩,⟨Z2015,(R (R Z6610 u44 44) u108 108),Z2015,Z2015⟩,⟨(R u127 Z3153 127),(R Z7407 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R (R (R Z4784 u22 22) u72 72) u86 86),Z406,Z406⟩,⟨(R u90 Z1317 90),Z5727,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2212 u44 44),(R Z6795 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3294 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z603,Z5011,Z603,Z603⟩,⟨Z1465,(R (R Z6011 u44 44) u108 108),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6982,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3585⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),Z6310,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2824 63),(R Z7203 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3938 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z5254 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6398 u88 88),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2932 49),(R (R Z7252 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4530,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),(R (R Z5402 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,(R (R Z6683 u44 44) u108 108),Z2096,Z2096⟩,⟨Z3213,(R Z7505 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R Z483 u26 26),(R Z4876 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1337 90),(R Z5801 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2342,Z6861,Z2342,Z2342⟩,⟨Z3397,(R (R Z7707 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),(R Z5072 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,Z6095,Z1530,Z1530⟩,⟨(R u49 Z2514 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5297 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,Z6486,Z1923,Z1923⟩,⟨Z2997,(R Z7307 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z268 u22 22),(R Z4642 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1168,Z5597,Z1168,Z1168⟩,⟨Z2136,Z6727,Z2136,Z2136⟩,⟨(R u63 Z3239 63),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4917,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1382,(R Z5826 u124 124),Z1382,Z1382⟩,⟨Z2359,Z6901,Z2359,Z2359⟩,⟨Z3467,(R (R Z7754 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z697,(R Z5125 u124 124),Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6162,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z7091 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3718⟩⟩,⟨⟨⟨Z87,(R Z4250 u84 84),Z87,Z87⟩,⟨Z934,(R (R Z5344 u22 22) u86 86),Z934,Z934⟩,⟨Z1940,Z6555,Z1940,Z1940⟩,⟨(R (R Z3092 u44 44) u52 52),Z7370,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R Z5691 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2171,Z6769,Z2171,Z2171⟩,⟨(R u127 Z3260 127),(R Z7553 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4946 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R Z5858 u124 124),Z1414,Z1414⟩,⟨Z2386,(R Z6951 u88 88),Z2386,Z2386⟩,⟨Z3536,(R (R Z7826 u44 44) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z722,Z5168,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6260,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4285 u22 22) u86 86),Z141,Z141⟩,⟨Z981,(R (R Z5369 u22 22) u86 86),Z981,Z981⟩,⟨Z2024,Z6623,Z2024,Z2024⟩,⟨(R u127 Z3164 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1321 90),Z5732,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2236 u108 108),(R Z6802 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,(R (R Z7626 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z613 u108 108),(R Z5025 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1493,Z6042,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6994,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3596⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z6331 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z7207 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R Z5264 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1873,Z6420,Z1873,Z1873⟩,⟨(R u113 Z2947 113),Z7265,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4592 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,(R (R Z5411 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2110,(R (R Z6688 u44 44) u108 108),Z2110,Z2110⟩,⟨Z3218,(R Z7512 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4881 u72 72) u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1341,(R Z5807 u102 102),Z1341,Z1341⟩,⟨Z2347,(R (R Z6869 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3420,(R (R Z7725 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z671,(R (R Z5077 u22 22) u86 86),Z671,Z671⟩,⟨(R u90 Z1538 90),Z6104,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),(R Z7039 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z5309 u84 84),Z864,Z864⟩,⟨Z1928,Z6512,Z1928,Z1928⟩,⟨(R (R Z3012 u114 114) u124 124),(R Z7313 u88 88),(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4680,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1179 u88 88),Z5607,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,Z6737,Z2144,Z2144⟩,⟨(R u127 Z3248 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4924 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1392,Z5831,Z1392,Z1392⟩,⟨Z2363,Z6910,Z2363,Z2363⟩,⟨Z3493,Z7764,Z3493,Z3493⟩⟩,⟨⟨Z707,Z5141,Z707,Z707⟩,⟨Z1627,Z6184,Z1627,Z1627⟩,⟨Z2700,Z7100,Z2700,Z2700⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4262 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z939,(R (R Z5351 u22 22) u86 86),Z939,Z939⟩,⟨Z1944,Z6566,Z1944,Z1944⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z7391 u44 44) u108 108),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z365,(R (R Z4772 u72 72) u84 84),Z365,Z365⟩,⟨(R u90 Z1265 90),(R Z5717 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,(R Z6779 u88 88),Z2182,Z2182⟩,⟨(R u63 Z3265 63),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,Z4955,Z579,Z579⟩,⟨(R u90 Z1432 90),Z5879,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2395 u102 102),(R Z6957 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3553,(R (R Z7835 u44 44) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z730 15),Z5173,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6275 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z7177,Z2753,Z2753⟩,Z3813⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4298 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z992 u52 52),(R (R (R Z5383 u22 22) u86 86) u102 102),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2029,(R (R Z6635 u44 44) u108 108),Z2029,Z2029⟩,⟨Z3182,(R Z7489 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1325 90),Z5739,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2241,(R (R Z6824 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3323,Z7650,Z3323,Z3323⟩⟩,⟨⟨(R Z617 u108 108),Z5031,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1497,Z6058,Z1497,Z1497⟩,⟨(R Z2476 u44 44),Z7000,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3614⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R Z6354 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R u116 Z2886 116) 120),(R Z7211 u88 88),(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R Z5214 u84 84),Z758,Z758⟩,⟨(R u100 Z1845 100),(R Z6374 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z7233 u44 44) u108 108),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4312 u22 22) u86 86),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1045 u22 22),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2045,(R (R Z6656 u44 44) u108 108),Z2045,Z2045⟩,⟨Z3196,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R Z4851 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1330 90),(R Z5792 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2319,Z6840,Z2319,Z2319⟩,⟨Z3352,(R (R Z7673 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),Z5042,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6072,Z1510,Z1510⟩,⟨(R Z2502 u108 108),Z7015,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4059 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z794 79),(R (R Z5279 u84 84) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,Z6450,Z1911,Z1911⟩,⟨(R u113 Z2958 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4616 u102 102) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1141,(R Z5434 u102 102),Z1141,Z1141⟩,⟨Z2121,Z6714,Z2121,Z2121⟩,⟨Z3224,(R (R (R Z7517 u44 44) u88 88) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u90 Z497 90),(R Z4889 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1364,(R (R Z5816 u102 102) u124 124),Z1364,Z1364⟩,⟨Z2352,Z6886,Z2352,Z2352⟩,⟨Z3452,Z7744,Z3452,Z3452⟩⟩,⟨⟨Z689,(R (R Z5083 u22 22) u86 86),Z689,Z689⟩,⟨Z1553,Z6131,Z1553,Z1553⟩,⟨(R u113 Z2539 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5320 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1933,Z6530,Z1933,Z1933⟩,⟨(R u63 Z3037 63),Z7336,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4718,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1190,(R Z5630 u124 124),Z1190,Z1190⟩,⟨Z2155,Z6754,Z2155,Z2155⟩,⟨(R u127 Z3253 127),(R Z7544 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4937 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1401,Z5839,Z1401,Z1401⟩,⟨Z2368,Z6925,Z2368,Z2368⟩,⟨Z3508,(R (R Z7808 u44 44) u108 108),Z3508,Z3508⟩⟩,⟨⟨Z714,(R Z5160 u102 102),Z714,Z714⟩,⟨Z1644,(R (R Z6214 u44 44) u108 108),Z1644,Z1644⟩,⟨(R u49 Z2719 49),Z7128,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4271 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z5361 u22 22) u86 86) u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2002,Z6604,Z2002,Z2002⟩,⟨(R u63 Z3140 63),(R Z7404 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z375,(R (R Z4780 u72 72) u84 84),Z375,Z375⟩,⟨Z1287,(R Z5724 u102 102),Z1287,Z1287⟩,⟨Z2187,Z6789,Z2187,Z2187⟩,⟨(R u63 Z3274 63),Z7581,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z593,(R Z5003 u102 102),Z593,Z593⟩,⟨Z1455,Z5991,Z1455,Z1455⟩,⟨(R Z2400 u102 102),Z6975,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3572⟩,⟨⟨(R u15 Z741 15),Z5179,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1733 u36 36),Z6300,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2779 u22 22) u56 56),(R Z7188 u88 88),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z5245 u84 84) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2921 49),Z7246,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4466,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1064,(R (R Z5396 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u120 (R u100 Z2073 100) 120),(R (R Z6675 u44 44) u108 108),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3209,(R Z7502 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z472,(R (R Z4870 u72 72) u102 102),Z472,Z472⟩,⟨(R u90 Z1334 90),(R Z5797 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2329,Z6846,Z2329,Z2329⟩,⟨Z3378,Z7695,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z648 79),(R Z5062 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z6083 u44 44) u108 108),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2509 49),Z7021,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5285 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z6474 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2987 u26 26),Z7292,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z249,Z4630,Z249,Z249⟩,⟨Z1153,Z5483,Z1153,Z1153⟩,⟨Z2133,Z6721,Z2133,Z2133⟩,⟨Z3229,(R Z7522 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u90 Z501 90),Z4908,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1375,Z5822,Z1375,Z1375⟩,⟨Z2356,Z6893,Z2356,Z2356⟩,⟨Z3460,Z7750,Z3460,Z3460⟩⟩,⟨⟨Z694,(R Z5093 u102 102),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6150 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R Z7084 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R (R Z5340 u22 22) u86 86),Z923,Z923⟩,⟨Z1937,(R (R Z6550 u44 44) u108 108),Z1937,Z1937⟩,⟨(R (R Z3068 u115 115) u124 124),Z7355,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4744 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1247,Z5656,Z1247,Z1247⟩,⟨Z2168,(R Z6765 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3257 127),(R Z7550 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,Z5849,Z1411,Z1411⟩,⟨Z2380,(R Z6947 u88 88),Z2380,Z2380⟩,⟨Z3521,(R (R Z7818 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z719,Z5165,Z719,Z719⟩,⟨(R Z1656 u88 88),Z6232,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2733 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z973,(R (R Z5366 u22 22) u86 86),Z973,Z973⟩,⟨Z2016,(R (R Z6611 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u127 Z3154 127),(R Z7409 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1318 90),Z5728,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2214 u44 44),(R Z6796 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7613 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z605,(R Z5021 u102 102),Z605,Z605⟩,⟨Z1470,(R (R Z6012 u44 44) u108 108),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6987 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3589⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1737,Z6326,Z1737,Z1737⟩,⟨(R u63 Z2826 63),(R Z7204 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z5257 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6402,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2940 113),Z7255,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4538,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R (R Z5403 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2104,(R (R Z6684 u44 44) u108 108),Z2104,Z2104⟩,⟨Z3214,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R Z484 u26 26),(R Z4877 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1338 90),(R Z5802 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2343,(R (R Z6864 u44 44) u108 108),Z2343,Z2343⟩,⟨Z3412,(R (R Z7713 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5073 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1532 90),Z6096,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2515 49),Z7032,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5298 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1925,Z6490,Z1925,Z1925⟩,⟨(R u90 Z2998 90),(R Z7308 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z270 u22 22),Z4646,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1174,(R Z5599 u102 102),Z1174,Z1174⟩,⟨Z2141,Z6729,Z2141,Z2141⟩,⟨(R u63 Z3241 63),(R Z7527 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z507,(R Z4919 u124 124),Z507,Z507⟩,⟨Z1388,Z5827,Z1388,Z1388⟩,⟨Z2360,(R Z6903 u88 88),Z2360,Z2360⟩,⟨Z3488,(R (R Z7759 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z702,Z5131,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6172,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2607 49),(R Z7093 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R (R Z4254 u22 22) u86 86),Z88,Z88⟩,⟨Z935,(R (R Z5345 u22 22) u86 86),Z935,Z935⟩,⟨Z1941,Z6562,Z1941,Z1941⟩,⟨(R Z3094 u44 44),Z7375,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4757 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z5692,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2172,Z6771,Z2172,Z2172⟩,⟨(R u127 Z3261 127),(R Z7555 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z565,(R (R Z4948 u22 22) u86 86),Z565,Z565⟩,⟨(R Z1416 u26 26),Z5859,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2387,(R Z6952 u88 88),Z2387,Z2387⟩,⟨Z3540,Z7828,Z3540,Z3540⟩⟩,⟨⟨Z723,(R Z5170 u124 124),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6264,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩⟩,⟨⟨⟨Z146,(R (R Z4287 u22 22) u86 86),Z146,Z146⟩,⟨Z982,(R (R (R Z5371 u22 22) u86 86) u124 124),Z982,Z982⟩,⟨Z2025,Z6624,Z2025,Z2025⟩,⟨(R u127 Z3165 127),(R (R Z7469 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4791 u22 22) u72 72) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1322 90),(R Z5736 u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2237 u108 108),(R Z6805 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,Z7644,Z3318,Z3318⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z5027 u102 102) u124 124),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1494,(R Z6046 u88 88),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3598⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R (R Z6332 u44 44) u108 108),Z1783,Z1783⟩,⟨(R u127 Z2846 127),(R Z7208 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R (R Z5266 u84 84) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1892,Z6424,Z1892,Z1892⟩,⟨(R u113 Z2952 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4594 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1129,Z1129⟩,⟨Z2112,Z6695,Z2112,Z2112⟩,⟨Z3219,(R Z7513 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z489,(R Z4882 u72 72),Z489,Z489⟩,⟨Z1343,(R (R Z5809 u102 102) u124 124),Z1343,Z1343⟩,⟨Z2348,(R (R Z6874 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3432,(R (R Z7726 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨Z676,(R (R (R Z5079 u22 22) u86 86) u102 102),Z676,Z676⟩,⟨(R u90 Z1539 90),Z6110,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),(R (R Z7048 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5314 u22 22) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1929,(R (R Z6514 u44 44) u108 108),Z1929,Z1929⟩,⟨Z3018,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4694,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5618 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,Z6738,Z2145,Z2145⟩,⟨(R u127 Z3249 127),(R Z7538 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4926 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R Z5833 u124 124),Z1393,Z1393⟩,⟨Z2364,(R (R Z6912 u44 44) u108 108),Z2364,Z2364⟩,⟨Z3495,Z7768,Z3495,Z3495⟩⟩,⟨⟨Z708,Z5144,Z708,Z708⟩,⟨Z1628,Z6194,Z1628,Z1628⟩,⟨(R u49 Z2706 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4263 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z940,(R (R Z5352 u22 22) u86 86),Z940,Z940⟩,⟨Z1948,Z6580,Z1948,Z1948⟩,⟨Z3124,(R Z7398 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z366,(R (R Z4773 u72 72) u84 84),Z366,Z366⟩,⟨(R u90 Z1267 90),(R Z5718 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2183 u108 108),Z6780,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3267 63),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4980,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1445 u84 84) u124 124),Z5911,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R Z2396 u102 102),Z6960,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3555,(R (R Z7836 u44 44) u108 108),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z731 15),Z5174,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6276 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2775 u22 22) u56 56),Z7178,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3814⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4300 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z995 u52 52),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2030,(R (R Z6636 u44 44) u108 108),Z2030,Z2030⟩,⟨Z3188,(R Z7490 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4795 u22 22) u72 72) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1326 90),Z5749,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2295,Z6829,Z2295,Z2295⟩,⟨Z3324,Z7660,Z3324,Z3324⟩⟩,⟨⟨Z618,Z5032,Z618,Z618⟩,⟨Z1499,Z6059,Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z7009,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3615⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),(R Z6358 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u120 (R u116 Z2891 116) 120),(R Z7213 u88 88),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25101 ok25101)
