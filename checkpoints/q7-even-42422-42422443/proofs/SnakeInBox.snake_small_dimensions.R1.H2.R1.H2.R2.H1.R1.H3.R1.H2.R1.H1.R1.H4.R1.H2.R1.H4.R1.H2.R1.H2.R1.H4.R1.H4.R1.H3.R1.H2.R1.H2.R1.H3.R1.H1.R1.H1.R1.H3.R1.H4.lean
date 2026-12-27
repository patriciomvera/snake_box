import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 8264825971336519286800) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 138553498501216) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 828753594659684364) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268844169) (lf 3244369) (lf 10268844169) (lf 10268844169)) (node (lf 32438747488267) (lf 9298275985030361579536) (lf 32438747488267) (lf 32438747488267)) (node (lf 5570600981) (lf 1004423672310235144) (lf 5570600981) (lf 5570600981)) (node (lf 8121131109) (lf 8117450179329202356244) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 136349911810076) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 14966898758) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 111063291478076) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1135014320024813612) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 113261241024556) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 990907373118521426) (lf 16040927463) (lf 16040927463)) (node (lf 1827007) (lf 9002902928456405270596) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 8855193839290336739344) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14765605060) (lf 7896134310629814681664) (lf 14765605060) (lf 14765605060)) (node (lf 16175194347) (lf 16375513100) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898317) (lf 6715389545532692463640) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134423) (lf 122610311200780) (lf 14430134423) (lf 14430134423)) (node (lf 7986798679) (lf 107763280150566) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 9664225296) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 15839256684) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 127556637229126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 15033172003) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 9298023798844391161900) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044840) (lf 1044909887320064008) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 17249050817) (lf 1098999263142838352) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 123154966773776) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532684431) (lf 8265123242996786741326) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186193) (lf 91269397528596) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892722831) (lf 3228009) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971431) (lf 7084369463003828371480) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978123) (lf 1004423673115541524) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 101166478721066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780456) (lf 95668786282536) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892581) (lf 1004418178241675324) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 134154512400466) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873428) (lf 1135014320695902262) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 8560054936911655288840) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333096278779019272) (lf 9298023783451228373008) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 5839151123) (lf 9298240000213807661152) (lf 5839151123) (lf 5839151123)) (node (lf 7852679251) (lf 129752305074196) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170760) (lf 3277173) (lf 87970662170760) (lf 87970662170760)) (node (lf 102266796662930) (lf 92369446043676) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956933029609626) (lf 1004403883382341674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114361) (lf 120958225186866) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780629) (lf 878297596123529256) (lf 10805780629) (lf 10805780629)) (node (lf 35738222026797) (lf 8265006128515753967656) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 990900776048754758) (lf 7315693637) (lf 7315693637)) (node (lf 974943) (lf 9002893914660080746552) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 119860592590926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 8560136001704948105224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326229)))) (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 6862891436130552741904) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 7600923349557583544374) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 1098971775351734284) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 96218878664843) (lf 7084252369413516525592) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852498965) (lf 81370235961356) (lf 7852498965) (lf 7852498965)) (node (lf 1135043461982863588) (lf 7748542319452104507412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7084387479601361141788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 655423) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 127555966140476) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 927848737299611694) (lf 14698111123) (lf 14698111123)) (node (lf 139100905906333) (lf 136350985551916) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 1062972121699680338) (lf 16040911015) (lf 16040911015)) (node (lf 8658067569) (lf 1098986069003206724) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 1409359877) (lf 1409359877)) (node (lf 11611218053) (lf 6715389541134645952528) (lf 11611218053) (lf 11611218053)) (node (lf 15839494340) (lf 9298086860234290741312) (lf 15839494340) (lf 15839494340)) (node (lf 16040943823) (lf 1062950674377408524) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1351139265865949226) (lf 9150359763266782461976) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1843415) (lf 134155384815628) (lf 1843415) (lf 1843415)) (node (lf 16712130791) (lf 115459861659686) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 927820693310300176) (lf 3691192343) (lf 3691192343)) (node (lf 11511308769138242289688) (lf 8043744272225569259548) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 106390194929471084095471648) (lf 16375513183) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067245757) (lf 120959835799626) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 9150593961442522431532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016103) (lf 81372987424776) (lf 16712016103) (lf 16712016103)) (node (lf 17248952545) (lf 9003074085033454960744) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 127004935774343) (lf 7084369458605781860368) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071978770998018190) (lf 9298239990318203011150) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242064) (lf 9002758786880050085908) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260774) (lf 9297996766251510611992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961290) (lf 14966636582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710259515448) (lf 127554758180906) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143619751945) (lf 981891931351760920) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 113260972589096) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345000124) (lf 129757942218856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778273) (lf 1008913531397734458) (lf 778273) (lf 778273)) (node (lf 680003) (lf 123157785346106) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 107761266884616) (lf 7449960523) (lf 7449960523)) (lf 3293449))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1333122668064743432) (lf 8855364976076177129488) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 120410953375891) (lf 1004384089891045384) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 3424633) (lf 87970662170760) (lf 87970662170760)) (node (lf 1089973376620322962) (lf 94568469331996) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057755) (lf 1004423674591936554) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 103366441533496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458905) (lf 878301994170105896) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 8265069178910537269288) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 1099000917913403462) (lf 15638241477) (lf 15638241477)) (node (lf 2105583) (lf 9003002001051137835064) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 1135026965952036954) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 138552290541646) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930605) (lf 945830694042075144) (lf 68727060930605) (lf 68727060930605)) (lf 3473689)))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 8264843985735028801552) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 9150593966940080570422) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 13153894412) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033517067) (lf 3473751) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 9150287705672744402968) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531287651155066900) (lf 1826828) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 138554908754148) (lf 1098959680724140052) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946329093) (lf 1597475) (lf 1946329093) (lf 1946329093)) (node (lf 35737953558569) (lf 9150422815860589019164) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 14094426194) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 13153992772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401632412) (lf 8264961094718503436332) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 1062970465587028060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034785) (lf 9003002007648207601732) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 4630683653) (lf 4630683653)) (node (lf 125355869667460) (lf 95667175669776) (lf 125355869667460) (lf 125355869667460)) (node (lf 61028331806791) (lf 9298167925027583557696) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 1098989367538040844) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3539297) (lf 5301739535) (lf 5301739535)) (node (lf 130304812884139) (lf 105563317338136) (lf 130304812884139) (lf 130304812884139)) (node (lf 1761433) (lf 14966489108) (lf 1761433) (lf 1761433)) (node (lf 16577880247) (lf 7231970444888118886438) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 1008913528579162128) (lf 5838921751) (lf 5838921751)) (node (lf 101717107875993) (lf 9298140883638609985564) (lf 101717107875993) (lf 101717107875993)) (node (lf 1153045214564941984) (lf 1062972119552196658) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719085) (lf 14093533264) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186389) (lf 16644595832) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 105564793733166) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175145189) (lf 8117233999950018412552) (lf 16175145189) (lf 16175145189)) (lf 3162371))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583082487942) (lf 7084387473004291375120) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843434513) (lf 9298140915524447191126) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 103364025614356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878470707) (lf 8265006119719660945432) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 1004413778718703654) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 8707691958588081111082) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 13087506460) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648939) (lf 138549740404776) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 1004423676336767044) (lf 1925315) (lf 1925315)) (node (lf 1056891) (lf 9002956961756329164850) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 115457848393736) (lf 16846266603) (lf 16846266603)) (lf 3244301))) (node (node (node (lf 92919001325703) (lf 3195211) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335497) (lf 8855401004873196158992) (lf 101716168335497) (lf 101716168335497)) (node (lf 981902380672499858) (lf 882780300131205128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 7748461254658811691028) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508531) (lf 100066027552796) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 12819300408) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 12348686392) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 1008913530189774888) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 9150593959243499175976) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941733) (lf 1044946171204460618) (lf 1941733) (lf 1941733)) (node (lf 2056431) (lf 9002893916859104002108) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 1117024662070427760) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 136353804124246) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590572) (lf 9003001974662858768392) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 15100813465) (lf 6715371526736136437776) (lf 15100813465) (lf 15100813465)) (node (lf 15906463941) (lf 9150449853951027707962) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 14093533196) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3391835) (lf 13624369291) (lf 13624369291)) (node (lf 1053937981860438154) (lf 7600815246673852039192) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12617996332616565440534) (lf 108858027065356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147495) (lf 9003001981259928535060) (lf 8121147495) (lf 8121147495))) (node (node (lf 702645114753925252) (lf 878285499884830736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136297) (lf 8855301932278463594524) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 15570821224) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 129755526299716) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477269) (lf 13087801408) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 9150422824656682041388) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 1099008066416705644) (lf 66528037642281) (lf 66528037642281)) (node (lf 8657838145) (lf 990902974870585418) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 1098993765584617484) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301985295) (lf 3309923) (lf 5301985295) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 123155503644696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2039961) (lf 1004413777510744084) (lf 2039961) (lf 2039961)) (node (lf 9150697582724241866934) (lf 9002893904764476096550) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 878297595049787416) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184553) (lf 9298275991627431346204) (lf 136902151184553) (lf 136902151184553)) (node (lf 942183) (lf 1004418177973239864) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 16375513168) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 846764701413228692) (lf 963877534855512118) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231151800) (lf 138550143057966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712081641) (lf 91268592222216) (lf 16712081641) (lf 16712081641)) (lf 3293443))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 8043645186436697161744) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513271052884099088) (lf 9298167939321234718810) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 9932767252) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 9150512885654113337368) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 1044957720237375526) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283625) (lf 101167015591986) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094462613) (lf 981891931620196380) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 9297978760649094119464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 1098986069003108415) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 9002857885863061717048) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1117005970372755534) (lf 1319067) (lf 1319067)) (node (lf 1613957) (lf 131954281152576) (lf 1613957) (lf 1613957)) (node (lf 16040943787) (lf 134149546344456) (lf 16040943787) (lf 16040943787)) (lf 3457297))) (node (node (node (lf 9731907717) (lf 3457359) (lf 9731907717) (lf 9731907717)) (node (lf 15637749897) (lf 9150593946049359642640) (lf 15637749897) (lf 15637749897)) (node (lf 6241804357) (lf 1004413776705437704) (lf 6241804357) (lf 6241804357)) (node (lf 9224480056519836713138) (lf 9002857866071852417044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 117658213859356) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 13154902084) (lf 8389369885) (lf 8389369885)) (node (lf 8255135803) (lf 129754720993336) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127827) (lf 878301994438541356) (lf 6107127827) (lf 6107127827)) (node (lf 106115557187741) (lf 95669054717996) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 122609640030288) (lf 1892455) (lf 1892455)) (node (lf 2023647) (lf 9002956967253887303740) (lf 2023647) (lf 2023647))) (node (node (lf 2214830105) (lf 6346364587667236257808) (lf 2214830105) (lf 2214830105)) (node (lf 1613961) (lf 136354072559706) (lf 1613961) (lf 1613961)) (node (lf 132507057873069) (lf 945837291111350284) (lf 132507057873069) (lf 132507057873069)) (lf 3522845))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 90117) (lf 90117)) (node (lf 4362346521) (lf 8855121781696298680336) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 136355548954736) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507057823917) (lf 1044926379994693644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11342585993) (lf 3375445) (lf 11342585993) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 6198808653873847435288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852417045) (lf 1044909887320743944) (lf 7852417045) (lf 7852417045)) (node (lf 13724936103172250681444) (lf 9002893894868871446548) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 138548935098396) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 13557555274) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 12617121852) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 13087653934) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 119858310889516) (lf 106115557073053) (lf 106115557073053)) (node (lf 16577798375) (lf 1004423677276291154) (lf 16577798375) (lf 16577798375)) (node (lf 9445859000902036996286) (lf 909834882237677636) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 873778601320824964) (lf 3359023) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 319523) (lf 9150341744470226436112) (lf 319523) (lf 319523)) (node (lf 15839346884) (lf 8265069192104676802624) (lf 15839346884) (lf 15839346884)) (node (lf 16175194343) (lf 846777889042399244) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59927477723179) (lf 7084324427007554584600) (lf 59927477723179) (lf 59927477723179)) (node (lf 16577650887) (lf 127550328922124) (lf 16577650887) (lf 16577650887)) (node (lf 7986798647) (lf 108862791794726) (lf 7986798647) (lf 7986798647))) (node (node (lf 85772108734596) (lf 13087408144) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524279021593) (lf 8265069172313467502620) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695248) (lf 15838576735) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852675792886373586534460) (lf 129755660517446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 15033172035) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 8855364991469339918380) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860028456) (lf 1062924286097981448) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 17249018097) (lf 1099005860212703312) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 131951059927056) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998051014) (lf 9150593980134220103758) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991999184976) (lf 6936723450620822208532) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222795) (lf 3260777) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 7600878297068635340824) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398212635) (lf 1062930883168428052) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621024313) (lf 103365502009386) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780440) (lf 100066832859176) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 127558113624156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282853224596) (lf 927848738104918074) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 565315) (lf 136351656640566) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 97865662087176) (lf 1925227) (lf 1925227)) (lf 3211529))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333122668064743462) (lf 7896134284241535614992) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7718264915) (lf 9298276029010826690656) (lf 7718264915) (lf 7718264915)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 3252619) (lf 87970662170760) (lf 87970662170760)) (node (lf 133053390700723) (lf 6715371533333206204444) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956382669815962) (lf 1004410480452206634) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018089) (lf 127555295051826) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094446217) (lf 11274616867) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026781) (lf 8855301938875533361192) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 1004423676470984774) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 1098979471933440056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 1135024766928781398) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 123159127523406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 7748515291257270468616) (lf 1941613) (lf 1941613)) (lf 3375385)))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 6510092321) (lf 7084252365015470014480) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 8265006136212335362102) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 11945787404) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 3359063) (lf 1812045835) (lf 1812045835)) (node (lf 129204361732267) (lf 7895909108658213191704) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852302357) (lf 122606686879756) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863588) (lf 945837291111841812) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8043618171436002656284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 1564752) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 129754989428796) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 12550627467) (lf 12550627467)) (node (lf 864795044787617948) (lf 138550008840236) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577781959) (lf 1098993765584617535) (lf 16577781959) (lf 16577781959)) (node (lf 8658067553) (lf 8117513256112264724548) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 4630585349) (lf 4630585349)) (node (lf 15369347241) (lf 7084324422609508073488) (lf 15369347241) (lf 15369347241)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 945863679390810124) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1351139265865949196) (lf 95667712540696) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 16711950551) (lf 1004393986301149204) (lf 16711950551) (lf 16711950551)) (node (lf 16712130775) (lf 127554489745446) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 927848735286345744) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719529) (lf 9298122869240100470812) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450596896) (lf 16376389748) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067180253) (lf 127556905664586) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 16107724912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 9150666019036560490540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 6936642379230459625480) (lf 136904835915945) (lf 136904835915945)) (lf 17248952513))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 8264961079325340647440) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 9298276019115222040654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 93468420816916) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892968591) (lf 3195245) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260750) (lf 7600923333064909127704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104575551798932480008470554) (lf 860288695038050342) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872496543863466164280) (lf 129753781469226) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31338296188949) (lf 1008913529116033048) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064487979) (lf 123156577386536) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 122608700489796) (lf 1990887) (lf 1990887)) (node (lf 9445872513899808129212) (lf 134155988795496) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221207) (lf 1080971125435793466) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 131953878499386) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 108860778528776) (lf 8255266891) (lf 8255266891)) (lf 3326217))) (node (node (node (lf 9740061028098951421958) (lf 3293511) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12416524455) (lf 9150512881256066826256) (lf 12416524455) (lf 12416524455)) (node (lf 133605092909203) (lf 1004393985495842824) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 6936804515414115024916) (lf 16443662547) (lf 16443662547))) (node (node (lf 10738606216) (lf 3449251) (lf 10738606216) (lf 10738606216)) (node (lf 1499191) (lf 8043555121041219354652) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1099000916034355242) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 107764488110136) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 927848736896958504) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 8855364989270316662824) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 122609103142986) (lf 1908965) (lf 1908965)) (node (lf 2105567) (lf 9003056044246666379320) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1080987068958376032) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 119861129461846) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 1098953083654373384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 8855139796094808195088) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 9150666024534118629430) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 13288128524) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 129205167055019) (lf 9297861658262689251352) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531287651154952212) (lf 122607894986764) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 138555110105316) (lf 8117513229723985657876) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10182728842672787832836) (lf 107214866432035) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 9297996768450533867548) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 14966997074) (lf 778331) (lf 778331)) (node (lf 68727732019261) (lf 115461874925636) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 1135011022429847708) (lf 9150404810258172526636) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1908841) (lf 1062972122370768988) (lf 1908841) (lf 1908841)) (node (lf 8658034753) (lf 9003074065242245660740) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 10000343173) (lf 10000343173)) (node (lf 15302197380) (lf 9297942718657935556624) (lf 15302197380) (lf 15302197380)) (node (lf 44535523106831) (lf 9298239982621621616704) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855513644349823500462) (lf 120952453726220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239499) (lf 3162467) (lf 3154239499) (lf 3154239499)) (node (lf 15906349229) (lf 113259898847256) (lf 15906349229) (lf 15906349229)) (node (lf 16711868569) (lf 1004400583371014164) (lf 16711868569) (lf 16711868569)) (node (lf 16577781975) (lf 8560136018197622521894) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 1080971122617221136) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297257) (lf 8855446047466539712540) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 846777891391242296) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 14764703824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 16913031292) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197728441) (lf 123156980039726) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712016101) (lf 8707529810309797806088) (lf 16712016101) (lf 16712016101)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981128999046) (lf 9297996761853464100880) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192721) (lf 8855446079352376918102) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 107762072190996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898505) (lf 3285391) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289668611578869858322) (lf 8855301930079440338968) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139091) (lf 122606687223846) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130805) (lf 9002920928561263624234) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428896601853558792) (lf 878304192388087836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399583387) (lf 6863008542915004121128) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1044942872669577284) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 7231970454783723536440) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 981897981551394894) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 120955406614536) (lf 15906726091) (lf 15906726091)) (lf 3293453))) (node (node (node (lf 10268778631) (lf 3244363) (lf 10268778631) (lf 10268778631)) (node (lf 128105521160359) (lf 8265123208911926280208) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089988771729391762) (lf 1004410478170505224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 8117396136133673811988) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 31339772698647) (lf 102265050841116) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 14966784056) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 115461069619256) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 1080971124227833896) (lf 1946378251) (lf 1946378251)) (node (lf 68723570745373) (lf 9298167911833444024360) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 1062960569982378058) (lf 16443547845) (lf 16443547845)) (node (lf 2056415) (lf 9002902924058358759484) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 1135039060579942512) (lf 1826959) (lf 1826959)) (node (lf 1908935) (lf 138552827412566) (lf 1908935) (lf 1908935)) (node (lf 13429788193594314358828) (lf 9003056017858387312648) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440925)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 7084306408210998558736) (lf 12953329809) (lf 12953329809)) (node (lf 15906611403) (lf 9298023806540972556346) (lf 15906611403) (lf 15906611403)) (node (lf 7449927759) (lf 14764703756) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578930204810) (lf 8264898033328603856920) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12618104422856248672278) (lf 115455096930316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 8560054953404329705510) (lf 8121147479) (lf 8121147479))) (node (node (lf 702645114753925252) (lf 878287698908119056) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136281) (lf 9150449837458353291292) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 15570108511) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 134153572876356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129505521685) (lf 13826023502) (lf 51129505521685) (lf 51129505521685)) (node (lf 516151) (lf 9297996777246626889772) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 747672307484426248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050873) (lf 9002956974950468698186) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1613957) (lf 3178809) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 113259361976336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 8855401038958056620110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 1098999263142838284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 131951596797976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136354475983000) (lf 122605479264276) (lf 136354475983000) (lf 136354475983000)) (node (lf 2039929) (lf 8707755006783841157158) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 10200834072) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 6715389554328785485864) (lf 136902151184537) (lf 136902151184537)) (node (lf 942187) (lf 1004423675531460664) (lf 942187) (lf 942187)) (node (lf 141304224522429) (lf 120960372670546) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990879889489084564) (lf 981891933365026870) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9445602264933595545760) (lf 102266795671606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803241) (lf 6936723444023752441864) (lf 136905372803241) (lf 136905372803241)) (lf 3318163))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 8265006115321614434320) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271053890756624) (lf 9298239996915272777818) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 140753663541480) (lf 115458653700116) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389081661512728588) (lf 3482023) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133603213631667) (lf 8043744270026546003992) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 1099000915765919782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018101) (lf 107764085456946) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 1008913529384468508) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 7084387486198430908456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 1099000917779185732) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 882806687403638840) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 1135020368882270286) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 7748434226463977652232) (lf 16846250187) (lf 16846250187)) (lf 3490065))) (node (node (node (lf 92919001325701) (lf 3490127) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468488) (lf 9298167898639304491024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852499027) (lf 122604673957896) (lf 7852499027) (lf 7852499027)) (node (lf 2007157) (lf 7305793440084505690132) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 119857237147676) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 13154115652) (lf 15101305051) (lf 15101305051)) (node (lf 16980599027) (lf 134152767569976) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107127819) (lf 981891932693938220) (lf 6107127819) (lf 6107127819)) (node (lf 139101174472891) (lf 8264925065921484406828) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 122610311200848) (lf 7047274567) (lf 7047274567)) (node (lf 2023615) (lf 9003002003250161090620) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 83572547584016) (lf 2214830097) (lf 2214830097)) (node (lf 1908873) (lf 138553095848026) (lf 1908873) (lf 1908873)) (node (lf 16980484331) (lf 990873288056143884) (lf 16980484331) (lf 16980484331)) (lf 3359007))))) (node (node (node (node (node (lf 548869) (lf 3522847) (lf 548869) (lf 548869)) (node (lf 6509830169) (lf 9150269686876188377104) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 138554572243056) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 11408850956) (lf 16980517101) (lf 16980517101))) (node (node (lf 11342651529) (lf 3391829) (lf 11342651529) (lf 11342651529)) (node (lf 90068884532266470469812234) (lf 85772107743256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852499013) (lf 1062972116733624328) (lf 7852499013) (lf 7852499013)) (node (lf 139104933028083) (lf 7748524305053594992660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 13556768842) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 115461338054716) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472877) (lf 123156845821996) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638257831) (lf 1044950569250971730) (lf 15638257831) (lf 15638257831)) (node (lf 2105473) (lf 9002920942854914785348) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3440943) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 15839494346) (lf 8855365002464456196160) (lf 15839494346) (lf 15839494346)) (node (lf 16175194319) (lf 882806686598234124) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 8264916047727113371672) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430036119) (lf 129749620613132) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 111061815083046) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 878301992559493136) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617518104) (lf 8855364982673246896156) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12986944728738600452128) (lf 15839518828) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139105067245805) (lf 134153707094086) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85835946946058649289785356) (lf 15033983072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 8265123224305089069100) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 1098953083653816328) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249018081) (lf 9003002015344788996178) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 136349106503696) (lf 100616656707719) (lf 100616656707719)) (node (lf 999912930287337614) (lf 9298167932724164952142) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 7231871355800711905300) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3309929) (lf 13892706443) (lf 13892706443)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 1099000914557960212) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515496) (lf 107763548586026) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1253401) (lf 927848735823216664) (lf 1253401) (lf 1253401)) (node (lf 1116994424628641944) (lf 102265856147496) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 129757136912476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 963877535123947578) (lf 270363) (lf 270363)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 101164197019656) (lf 7315742795) (lf 7315742795)) (lf 3227913))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333122667058085896) (lf 8043708236831480463376) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 63227757748243) (lf 74773166129160) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 7231925398996240449556) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731948680) (lf 3375481) (lf 9731948680) (lf 9731948680)) (node (lf 133053122240658) (lf 7084306414808068325404) (lf 133053122240658) (lf 133053122240658)) (node (lf 1810525) (lf 1004413778987139114) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 129754318340146) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268876937) (lf 11274838056) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311931) (lf 9298023796645367906344) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 1062958370959122502) (lf 15906709733) (lf 15906709733)) (node (lf 2105595) (lf 8117513249515194957880) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1008926176385433690) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 131955220676686) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930667) (lf 9002893888271801679880) (lf 68727060930667) (lf 68727060930667)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 7600761199080276983824) (lf 10805813401) (lf 10805813401)) (node (lf 14698537163) (lf 9150512902146787754038) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 12348489740) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885787659) (lf 3408215) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 8264843990133075312664) (lf 102815948431499) (lf 102815948431499)) (node (lf 1531287651155066948) (lf 1564684) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 138555110105330) (lf 990873288056635412) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 778320) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 134153036005436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898730668) (lf 6863008545114027376684) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 8658067521) (lf 8560235113882099269700) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 1409392645) (lf 1409392645)) (node (lf 11544100996) (lf 8855211853688846254096) (lf 11544100996) (lf 11544100996)) (node (lf 44535523139655) (lf 8855446067257749012544) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 1098986069003108364) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 12684992683) (lf 100065759117336) (lf 12684992683) (lf 12684992683)) (node (lf 15101255833) (lf 1004396185324437524) (lf 15101255833) (lf 15101255833)) (node (lf 16712130743) (lf 129753513033766) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659603) (lf 963877532305375248) (lf 5838659603) (lf 5838659603)) (node (lf 106115288719513) (lf 8265123215508996046876) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821469) (lf 1004410480989077554) (lf 17248821469) (lf 17248821469)) (node (lf 139105067180221) (lf 129755928952906) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663780156267462668) (lf 16643981347) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 100067235512366) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257833) (lf 7231790284410349322248) (lf 15638257833) (lf 15638257833)) (lf 17248821441))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 819750800968704134) (lf 9150404794865009737744) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62128917192783) (lf 8265123247394833252438) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132188991568) (lf 97866467393556) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 7896071238244798824472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 1004410480183771174) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 134151828045866) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31337759285257) (lf 1080971123154092056) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 131952670539816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547)) (node (lf 9335178535360133824700) (lf 134156257230956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221199) (lf 1135014320964337722) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 136351925076026) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 111059801817096) (lf 7181262891) (lf 7181262891)) (lf 3178765))) (node (node (node (lf 9740061028098951421956) (lf 3342663) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11342766217) (lf 9298086833846011674640) (lf 11342766217) (lf 11342766217)) (node (lf 133605361344659) (lf 12818907144) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 7231952420594004721684) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 8264916049926136627228) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 12819251250) (lf 8389369947) (lf 8389369947)) (node (lf 8389615731) (lf 108863999754296) (lf 8389615731) (lf 8389615731))) (node (node (lf 6789122479188201341064) (lf 963877533915988008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738221912093) (lf 9150512894450206359592) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 1004418179181199434) (lf 16443613413) (lf 16443613413)) (node (lf 2105535) (lf 7748515319844572790844) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 123159664394326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 8117513223126915891208) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 10805780625) (lf 9297861653864642740240) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478159274122) (lf 8265006138411358617658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 13556596748) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3539287) (lf 13624270987) (lf 13624270987)) (node (lf 837765199746654346) (lf 6346436649659320827928) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1761367) (lf 107758515421196) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8560235087493820203028) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 117660831105059) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023607) (lf 8043645193033766928412) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 14765514844) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 120959433146436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025429) (lf 13087719478) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898615964) (lf 7084387488397454164012) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 66528037642343) (lf 1098999263142838335) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657969249) (lf 9002956972751445442630) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 15302230148) (lf 100065222246416) (lf 15302230148) (lf 15302230148)) (node (lf 61028197556295) (lf 9298276011418640646208) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 134148203872268) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 3195235) (lf 5301723147) (lf 5301723147)) (node (lf 129754989961386) (lf 117657945423896) (lf 129754989961386) (lf 129754989961386)) (node (lf 2040033) (lf 1004410478975811604) (lf 2040033) (lf 2040033)) (node (lf 16577781943) (lf 9002857875967457067046) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 1135014318145765392) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 9298167905236374257692) (lf 136901614297241) (lf 136901614297241)) (node (lf 876645) (lf 1004410481391730744) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 15570108496) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506840682645) (lf 878304194132918326) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197728417) (lf 131953073193006) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835899561) (lf 9002677715489687502856) (lf 136904835899561) (lf 136904835899561)) (lf 3195139))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652230) (lf 7600923328666862616592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513271053890756686) (lf 9150666042126304673878) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 108861583835156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 18143082815497) (lf 3375473) (lf 18143082815497) (lf 18143082815497)) (node (lf 11289920813158002606098) (lf 9298023787849274884120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 1004418176765280294) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130793) (lf 990885382684540970) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345598984) (lf 927848736091652124) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 8264961092519480180776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1089999768121016514) (lf 1062957271447494724) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056879) (lf 8117414170323392626744) (lf 1056879) (lf 1056879))) (node (node (lf 516111) (lf 1008919579315667022) (lf 516111) (lf 516111)) (node (lf 1459221259480481796) (lf 119859653066816) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059)) (lf 3326221))) (node (node (node (lf 11342520455) (lf 3293515) (lf 11342520455) (lf 11342520455)) (node (lf 12416524425) (lf 8855419019271705673744) (lf 12416524425) (lf 12416524425)) (node (lf 1089990970752647314) (lf 891787499385962504) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 9002839851673342902292) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 3219847) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 105563585773596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 12819333180) (lf 6510321693) (lf 6510321693)) (node (lf 8255332443) (lf 120958627840056) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 1135014319756378152) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227884572) (lf 9150666016837537234984) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 2007269) (lf 1062972121162809418) (lf 2007269) (lf 2007269)) (node (lf 2056383) (lf 990895278289190972) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 5756068777307456864272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630345) (lf 123159932829786) (lf 1630345) (lf 1630345)) (node (lf 139104396091627) (lf 9932275724) (lf 139104396091627) (lf 139104396091627)) (lf 3473693)))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 7600815242275805528080) (lf 15100813457) (lf 15100813457)) (node (lf 15906611397) (lf 9298167921729048674362) (lf 15906611397) (lf 15906611397)) (node (lf 7449927727) (lf 15570108428) (lf 7449927727) (lf 7449927727))) (node (node (lf 909820593553129611) (lf 3473755) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1053944579064422538) (lf 6420241640352802766872) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248573974) (lf 122609640030220) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 101166210285606) (lf 8121147447) (lf 8121147447))) (node (node (lf 85772108734610) (lf 878297594512916496) (lf 85772108734610) (lf 85772108734610)) (node (lf 35737953443865) (lf 9298023790048298139676) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 15571083368) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 13288210502) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 14362894422) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 8265006130714777223212) (lf 516143) (lf 516143)) (node (lf 13282160193960349040680) (lf 9126903816) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249050865) (lf 990907372917112912) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 117657408552976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 9150548944137946316878) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 1099005860212703244) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3178857) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 136349643374616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794139) (lf 1004418175557320724) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 1098969576328790054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 10201096216) (lf 14429642899) (lf 14429642899)) (node (lf 136901614182553) (lf 7084324435803647606824) (lf 136901614182553) (lf 136901614182553)) (node (lf 876611) (lf 1062972119954849848) (lf 876611) (lf 876611)) (node (lf 139104664527069) (lf 127557442535506) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615939732) (lf 1008913531129298998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145129) (lf 7305658325498614562824) (lf 16175145129) (lf 16175145129)) (lf 3326211))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 8855301925681393827856) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 9298276025712291807322) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 120956211920916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10035389081661512728584) (lf 3506545) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133602945163411) (lf 9150593950447406153752) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 12819185706) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114409) (lf 11946033202) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416393367) (lf 1080971123422527516) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 9150422822457658785832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 909835982755938374) (lf 7047258181) (lf 7047258181)) (node (lf 1007679) (lf 7748515317645549535288) (lf 1007679) (lf 1007679))) (node (node (lf 1319055) (lf 981902379597906006) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 138551351017536) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 8117369107938839773192) (lf 16846250155) (lf 16846250155)) (lf 3178773))) (node (node (node (lf 10268778629) (lf 3178833) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 9150666003643397701648) (lf 1400875) (lf 1400875)) (node (lf 6241804309) (lf 1004418174752014344) (lf 6241804309) (lf 6241804309)) (node (lf 68727597867123) (lf 882786896194338836) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 123155772080156) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 14966882372) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 107764756545596) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 1008913530458210348) (lf 6107389979) (lf 6107389979)) (node (lf 103916399599773) (lf 102266124582956) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274535) (lf 129757338239056) (lf 7047274535) (lf 7047274535)) (node (lf 1958111) (lf 8117459212916736180292) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 6715299469142098378768) (lf 4362346525) (lf 4362346525)) (node (lf 127556637982856) (lf 131956428636256) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726061) (lf 1098959680723648524) (lf 15906726061) (lf 15906726061)) (lf 3408159))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 85771570872336) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 138555109113976) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091565) (lf 828755793682972684) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082665643) (lf 6862891440528599253016) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241689621) (lf 1099000913752653832) (lf 6241689621) (lf 6241689621)) (node (lf 139104933028069) (lf 9002902902068126203924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 3408255) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9150404801462079504412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 14966931530) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 120958896275516) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 878304193596047406) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472861) (lf 131952938975276) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 8658067577) (lf 945863679390908484) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3457327) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 94567664025616) (lf 417827) (lf 417827)) (node (lf 129757137682628) (lf 9150512907644345892928) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194287) (lf 1044936275599491084) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997286160605194) (lf 3408225) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 8855211858086892765208) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 129757338238988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 11140726822) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910035) (lf 878304191582781456) (lf 1677910035) (lf 1677910035)) (node (lf 11511308765289750265880) (lf 9298086840443081441308) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12987084341976450695200) (lf 16376127604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 13556645962) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 16107044899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 6124985639985762959368) (lf 16175145191) (lf 16175145191)) (node (lf 17249018049) (lf 8707908153360427843666) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4765048839) (lf 3326269) (lf 4765048839) (lf 4765048839)) (node (lf 127005875314855) (lf 138548129792016) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998050958) (lf 9150666037728258162766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577312605488510992464) (lf 7748380189865518874644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 855780147877691534) (lf 7084387477402337886232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033349713947) (lf 12819152934) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950943288) (lf 11409162282) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13745439023113) (lf 963877532842246168) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120665752) (lf 105564391079976) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 134155183489116) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270359) (lf 981891933633462330) (lf 270359) (lf 270359)) (node (lf 614467) (lf 105565599039546) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 103363220307976) (lf 7315742763) (lf 7315742763)) (lf 3260681))) (node (node (node (lf 9740061023700435124228) (lf 3211591) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920940896786378440712) (lf 8265069165716397735952) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605361377491) (lf 122604673400840) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 7748434233061047418900) (lf 16577896691) (lf 16577896691))) (node (node (lf 10738606222) (lf 3408249) (lf 10738606222) (lf 10738606222)) (node (lf 133053390676114) (lf 9150341751067296202780) (lf 133053390676114) (lf 133053390676114)) (node (lf 6510321755) (lf 1004418177033715754) (lf 6510321755) (lf 6510321755)) (node (lf 16712016057) (lf 134152364916786) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393365) (lf 13087604776) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 7896134297435675148328) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 1098987168514752575) (lf 16443580645) (lf 16443580645)) (node (lf 2105591) (lf 9002956965054864048184) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 1080983770423492698) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 136353267253326) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930661) (lf 9002902895471056437256) (lf 68727060930661) (lf 68727060930661)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 8043483056850111528976) (lf 10805813393) (lf 10805813393)) (node (lf 15772278987) (lf 8855401025763917086774) (lf 15772278987) (lf 15772278987)) (node (lf 16980484269) (lf 12616957964) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033271307) (lf 3424599) (lf 5033271307) (lf 5033271307)) (node (lf 129205167038635) (lf 8855139800492854706200) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531274456344330260) (lf 778252) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 136355885498596) (lf 1062930883168305172) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1946361877) (lf 3539327) (lf 1946361877) (lf 1946361877)) (node (lf 1515577) (lf 8855274910680699322396) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 1826896) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1008913530592428078) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 7084369473998944649260) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 1044956066809110620) (lf 15503777959) (lf 15503777959)) (node (lf 8658034801) (lf 9002956971651933814852) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 4630618117) (lf 4630618117)) (node (lf 15302230184) (lf 9150359758868735950864) (lf 15302230184) (lf 15302230184)) (node (lf 61028331806795) (lf 9150593972437638709312) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 1098987168514752524) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3514795) (lf 3154255887) (lf 3154255887)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (node (lf 2040023) (lf 12819005460) (lf 2040023) (lf 2040023)) (node (lf 16577880279) (lf 134151559610406) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659591) (lf 981891930814890000) (lf 5838659591) (lf 5838659591)) (node (lf 136902151184567) (lf 8855419025868775440412) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304993) (lf 122607492530226) (lf 15101304993) (lf 15101304993)) (node (lf 139105067049149) (lf 134153975529546) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736230924) (lf 16643981379) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 102266258800686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 7748299118475156291592) (lf 136905372803301) (lf 136905372803301)) (lf 9482761497348356702400))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531660455) (lf 9297978747454954586128) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 53331750412305) (lf 9150566962934502342742) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 101165002326036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8043645190834743672856) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1004411579695415334) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710125199416) (lf 6936804527508742930474) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330320810210796666888) (lf 1135014318682636312) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 136350717116456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 990899676537126980) (lf 1990891) (lf 1990891)) (node (lf 9445872510601273245884) (lf 990889780731052082) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 516123) (lf 927848738507571264) (lf 516123) (lf 516123)) (node (lf 1663171) (lf 138550948364346) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 9127460872) (lf 16040960235) (lf 16040960235)) (lf 3195149))) (node (node (node (lf 9731907719) (lf 3162443) (lf 9731907719) (lf 9731907719)) (node (lf 15637749927) (lf 8265105194513416765456) (lf 15637749927) (lf 15637749927)) (node (lf 1089990970954113218) (lf 14966390792) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 828743700665794580) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 9150359765465805717532) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241869853) (lf 14966734898) (lf 6241869853) (lf 6241869853)) (node (lf 8389615723) (lf 111063023042616) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 981891932425502760) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 8855446054063609479208) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 1004423676739420234) (lf 15906676933) (lf 15906676933)) (node (lf 2056439) (lf 8117450201319434911804) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1135030264486920288) (lf 1826967) (lf 1826967)) (node (lf 1630405) (lf 131955757547606) (lf 1630405) (lf 1630405)) (node (lf 13429788193594314407980) (lf 9002956938666584981512) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375389)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 12953329817) (lf 92368640737296) (lf 12953329817) (lf 12953329817)) (node (lf 14832722117) (lf 8855301948771138011194) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 655372) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064430763) (lf 92369177608216) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12618104422856248672326) (lf 122608700391436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147507) (lf 9002956945263654748180) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657349) (lf 138551552344099) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772715033) (lf 8265006121918684200988) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 14967079004) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 127556503011396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143888187405) (lf 13087752250) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 8264979109117012951084) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 1099000919389798492) (lf 66528037642341) (lf 66528037642341)) (node (lf 8657969217) (lf 945866977925791818) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 102264245534736) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 8043744299713359953998) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 990907372917112844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 3228003) (lf 5301723143) (lf 5301723143)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 1004411578487455764) (lf 1843353) (lf 1843353)) (node (lf 16577650871) (lf 7748515307749944885286) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 878294296514854936) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 9298239962830412316700) (lf 106115288604825) (lf 106115288604825)) (node (lf 876647) (lf 122607895183416) (lf 876647) (lf 876647)) (node (lf 141304224653533) (lf 15838576720) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 927848737836482614) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 136351119769646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241449) (lf 6272640657369000624136) (lf 15638241449) (lf 15638241449)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 7896071233846752313360) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076880) (lf 9150593986731289870426) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507124990184) (lf 111060607123476) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361882121) (lf 3441009) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 7896134288639582126104) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 1004423674323501094) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130745) (lf 9003074050948594499626) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345582600) (lf 963877533110681628) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150620029098) (lf 8855256902879259574312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1062972120760156228) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 8707709980683172020280) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 1080977173353726030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1876165) (lf 123158187999296) (lf 1876165) (lf 1876165)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819)) (lf 3375377))) (node (node (node (lf 84122371432581) (lf 3359055) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637881001) (lf 9298140877041540218896) (lf 15637881001) (lf 15637881001)) (node (lf 8929206034056095482002) (lf 909801897895477256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 8117414150532183326740) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 113260167282716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 14966816828) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255266907) (lf 127555697705016) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107144219) (lf 13087637548) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187757) (lf 9298275998224501112872) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876165) (lf 1099000918181838922) (lf 1876165) (lf 1876165)) (node (lf 2023663) (lf 8117513251714218213436) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 6198790635077291409424) (lf 1318945) (lf 1318945)) (node (lf 1908933) (lf 131956025983066) (lf 1908933) (lf 1908933)) (node (lf 16175177963) (lf 882786895388639244) (lf 16175177963) (lf 16175177963)) (lf 3490077)))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 8264898028930557345808) (lf 15101075617) (lf 15101075617)) (node (lf 129757137682628) (lf 9298239979323086733370) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449731119) (lf 15838576652) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3490139) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 14430134471) (lf 120952655151116) (lf 14430134471) (lf 14430134471)) (node (lf 7986896983) (lf 103365233573926) (lf 7986896983) (lf 7986896983))) (node (node (lf 83572884127876) (lf 9663963152) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023593) (lf 7896134290838605381660) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 15838576703) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 115462009143366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 14631329882) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 9150449846254446313516) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004648) (lf 828737101985054728) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249050849) (lf 1098993765584617552) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 119856431841296) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 9298122896727891165262) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 1099008059235991564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 138548666662936) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 990873288258060308) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295481) (lf 9002956955159259398182) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159239) (lf 13087473688) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 9150359772062875484200) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106994141370981130044981282) (lf 1099000916973879352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 129756465823826) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282853224602) (lf 1080971125167358006) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1153027620231119008) (lf 123157516910646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712016041) (lf 93467615510536) (lf 16712016041) (lf 16712016041)) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999369) (lf 9150449830861283524624) (lf 57728185999369) (lf 57728185999369)) (node (lf 6107619411) (lf 9150666047623862812768) (lf 6107619411) (lf 6107619411)) (node (lf 1990771) (lf 127553281785876) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512712200) (lf 3539313) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133603213598867) (lf 9298239960631389061144) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 14966669354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 115460666966066) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715631349909) (lf 1135014318951071772) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 7600923341861002149928) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 8117450199120411656248) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 117661569302606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 7231970428395444469768) (lf 15772246187) (lf 15772246187)) (lf 3277077))) (node (node (node (lf 11342520453) (lf 3211601) (lf 11342520453) (lf 11342520453)) (node (lf 32438747504683) (lf 9298239956233342550032) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852417093) (lf 990866691188293640) (lf 7852417093) (lf 7852417093)) (node (lf 8389599349) (lf 7748515297854340235284) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 13289119814) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 108864268189756) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1080971124496269356) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021037) (lf 105564659515436) (lf 139100906021037) (lf 139100906021037)) (node (lf 6912794663) (lf 134155384815696) (lf 6912794663) (lf 6912794663)) (node (lf 1958079) (lf 8707755023276515573828) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 7084234350616960499728) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 11140382732) (lf 139104396091621) (lf 139104396091621)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p32383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x942881c5110f32149a87cce5d1e0e067470d4eb78f3213d408790dd209643e2723c36321fd11ce1e884729c8b3914723848b1d6d3916241847f1c8944061b690ff89ea435a87ec3a5017e3fe287dc58520b2003c12950f983fa0d8c87bc175035143d62418f8aa1e31e4428a90ed08be225c44c890511f6229444690f10a4d43ce0ba851521da117c44b8899120a23ec3f7888d035243c60e3849aa1df1e4427a90dd03fe22c40d487f990ae1fe286bc20b21ad43b60be86f908be1332875c081042a05b2874c70106ad439e040821501c2013c05f824c8a57144429550e58c4618842aa50e3874604dc18250e183fe13d428887910a4e1b1486fc8a911d323ac47450dd8a2207fc27a8526a1b716142e05081809a00cc0434b998aee4202588ce991f2212047d244738cee11ca577cb9916362c441b08aee9ef306040dc4eb98f3a181c3a34e499c923afc2408eb89ee333146c684811ab539e673c8f7909023dc286ccf1b1cc612047a04473820e11ca86bc5110f32149c81c83aca1ab05dc22f84ca98330f3c2ef8554973330645cf83631731434e2a6801b04a50d661d08358a1a307640f1816ca19f00d40268086903b171c046853f050622ec424881c9b4f36ec6d3819d1b3543360f081ef02d9432e07e8474a193005400d8086a18f006404350c58a3a146425d50c3809a094a860c51b0a3a11ba2c6c58d0b121e0a16ac22705a942fe106816c98330d9c1b68c18a17b0f4407e8472a1771c041ac50318f3a40c285cc7a1077542de1e88472a16b15ec022859f216701a47c2c8c50f93228c3e44e359c5e38c42168e349f033e047c2842d1f113fb62c2824e90473fb441150b1815e0aea1adc3a106b542be1d0870106b542b60c181bea157177c04d829aa153083c07342cd874a0b32853c39f04220eda852c5750469428e7028e0f0546387a850c55d0b3d427e164909d8c5e18ac2aa509b844a023414250998f5a0efa84bc26b0612095284acdc501ae3832849d093212a2ef41908bc2a12b0c4c18d8bdaa1272af455683151561424601b8118a11f1e2438f508d9d42097478b4fdd878e17347ee9088a1170e84334866d06ad42261128091050921864518860a10f15dc01d8232a10b15d434550838e821a323f0c8490fc1420601d82309be3084c3b987650a1214c26f6cded091211f46f74ded9bda120c6f84fc98b1e3f2283fc39f0f5a087c1dd507d8f5a14c283dc7a10e9541e63d6821f1fa141de30c839d015e0ae283ac0bf01cd41ce1c390718f423f42837c6190bd21922836c78d075541ae288879508a614a2834c21b1fa1419e1e1856107a94196046901a9fcb157c7f25063a08e1e6c3c1482d879a147c28e83ec81d723cc41640e581d607740725061806e08ca82fc0c101c511de083847685eb0e6c17a505d80560f54032905b8f86216a82cc56b046140ce1cb9032a0af00ac1ea5055879a014406583ec85bb008c7ea82dd0611414e4259051920a208a827c1df03e2038a826c5110a52069c825c8a7209323ec3f850478dfa1bec2aa5045873e1e9c19783bea0870e7c1df5041839a036a81fc21b01d540f60bb84ce888f147c0658446a077144410590330a5240e64299037915e22b281ac39b062240ce10583aea06318843c1502f843e0efa816c677020e0b92815c0bf2053086c07041c38cce1554354868e838307040ec81c2a02b14fc80a85f0a04f15fc02383e28f8723d43e150258c4e1962811c79d0e8940860a8901f911624143f1501d8e2a17c280dc02701ae029280cc7b310b1405e29f9015919223cc45950138c7e40462e285eca01f171c15285eca01b1c5c29a500b87aa17c4804c85d119b238c46650078d6e050c184486f90de23cc42c500583fe075c29387fb120a22923efc8d30fbd400e36886d90f0540060cf80aa9fff1fac45788ee9ffb189432c4ffb83ba076c166877706153fe631382cc9fef20d448288e49feb1bfc26f41238ad608ba08ec1230026047232ec6d50dc61e0a2f9c58504e60bfc2f7c05304a514d62f985350bdd05660ac815f023105667f481f502b2046232bc6570ed219727f9c5c50be13fc62aa86330cd21e0a7f4c0f901ee07d27efc26b0459201e7f48806888f18c422342cb874a0b2a3a7c51f0c62112a3a6c74d0eca1d3a002c00500063f7a407c51f088d1efe3df880e9fdf2034435c8a310d53fb648288d490cb23cc43747b38f6621927f5c8651fd323cc45e481791e6205a7f3c86710e13f9638b85f09fc704e40fa4fe1800a000445fc57b07c11ede3db88be90cf1edc4334fdf8b8a10227eec4090f76206a7edc5f110de23cc464480991ea202243ace0f0566387a163c3a5058d1eee3dd8874906323cc40348199062238c40c4fd981fa04827ebc8ab0fb3236c3ec4141827a05040114fd5827e04ec0114fd3826a04cc0114fd1873e0ef27e7c6ff030a137a7e6c0af01b93f2e32c85650cb53f2602b82529f8f146c20684469f8b0de410883bc83ab07540e686f3069e1c84420890511ed0eb61cb83ac8d2703ec172468d8d2615143464fc381f63f0633682e49f7f076c0f181be9f7b07740f281be9f77121423c8f669f73152c16d82549f6f1db43b2818306b13ed607d80230aa60b9a7d9cf0b0c7e3c227d8cee50c7e3b8a7d7c04f00a607d27d6c2a7054638127d5c20b0755) (ReplayFast.packedGroup 6 0xebe1cb83ae85730e7415c4285844a0a12141c2250505227e1038fcc8a53144429443df878a0f7a1f1c3c507c50bde1cd82f6847b088c11e423b844608ea15dc39d057510261e38408857b0e7415e42d7844e0b5a42bc3971f550eae1cb83aa87530e5c1d443d587860f521f0c3c507c1132e28984ca899f144c26744398a2e10e2264c51309911ffe42b87fe90ab215c42a484590ae2112415c8571055205642b88148fdb215c3f641d7915e075a444c8af11111fde45787f690f722bc43d4849915e227a3edc8af0fb51fae45787ea801b212400648479092211a3eac8490fa91f2e42487ca9067212441947b991461ee23e9c8a30fa5236646d88d890f3236c43c482791b6209a410c8db1041204e46d8812910f23ac443488f91d6223a470c8fb11f1226647d8898910b23ec442481f91f6207a45bc905116d1ef648287bc912f241444b488b920a222a43bc90510ed21064828840906b241441a48d391a6238241fc8d3107d2206471888090e7238c43947d191c61f4243fc8f510fd20f647a883c916723cc45947b191e61ec23b1c90b0ec5241e48787629207241c3b148bb921a1d8a45cc9090ec522de48187628a7f22dc29f48b5916a14fa459c8b30a7d201645d853e900722e429f41d79006075a400c80103ad1ffe40281d68ff71ffc0eb47bd8ff6075a006c7bd00191ee63dc800c8f6b1ed400647b18f6200321a6c39906990d3e1cc834e899b144c26644978a2a125a24dc5150935126628a8498893b145424e443b8a2e10ea203c3c7080d102e1e3840a880b0f1c20251038a22149a291c5110a4514962888524a1ff082c88150fb84de43ea874c3a121d13fd628d8ff4a19f09b486750b9873e42e284cc21f213142ee1d090baa1970f44865506b841241aa873c799206542262e69088a04f086c83a44778cee11da7fcc3c5204d3f3e1d28ff88a0b14147e74fdf806e3f7a164c3a50591112e28f844a89b7146c26d4415879e1052222c51f0889110e28f84428893147c224430787460c1a185c3a306150c361d1830c88df0f44237435d87420d721abc3a106ad0d561d0835488e30f4423844a78a3a129a182c3a306090c261d183089f8b0e847e243ed879a0fb223ac3d108e90ee61cf83b887770e7c1dd43b7873e0eda7e3c6251f8d138e28d84e289bf146c26f44dd8a361372270c51b09c114c628c8530a1830f34884507387a24302803c57520c13d4e10890729b4f0e8c80348938ace1a2a408c6270cb51f9e0a883bf9152098647587e682b305644498f5304c20e7c55e8b4f077e086c52280611d3a433c6e2426182b2224c55e835f169e301c5ed83970f1a080c1d5884f11d62044130805b00c2369a81fd025176d3d4e7a98abd210e2d3c60383470fca2e241168123045e003c01a85410aea15c481582510fe33904757848b1d411f961af837707062f34580817503f2043c27c81a90fe223ec3f2815700b6018481f8a44a05744448158c03148a17a40308dd68ffb1ff40eb4f53806e08b47a98c0721ce00dc0858abd06be2f6c1cb878d04060eac42788eb0fce0544092812b02522fc45e186b70746047c07d8308a1cf00dc11683471ea70e0c08e48938d1a05641af8c071ea643fc1cf8217077e0d7c84390ff065a2f0c1cd84b709622ffc5f885110f1613cc352813105ee20d441c8905115e229444985270936082422e8a4521ce392287fcbdb210312dc5ff8f5989e6435a7a9c159006e08cc2b88f53073e085c0b383be9ea70d7c6038bdb02ce3be477d871521fd368e0d881f49a67159c2e088ad8a961a2a0acc68d02b120de4758810877b22bc449415f91d620da0acc15f180e368c01b82330ae205645ed83bd157a0d1c08e908104061e341cb8f591a663d5c836871510a63d5445788ad0a12149c5ff43bd980e057c6d1815917b600dc1198571210e0ef47a990819df21c5c77d4f539ea63d6424290fe877b301c0af81671b45056601b82330a8208b45a7839f221a41a455e9081148a01841dc83bd068a07640ee81e104220be40ac8b01003209446d98bcd06d6371a888c6270ca936ce14383549b47368c5ed8db3068e421c55e911316022d3c88881b9041e445a888d08722262c040c18bcd06ca444288bca45219e44560308dc4a2270dc4888cf531eb2122c7354db397b636cc580820d038206e42728183179a0d9487fc4b71d6b435c5ff4ddf842a03a26d9c3711b5712dc87f8bfe9b470e7c8868abd1b56368c1dc4dab969e2e24116822f001e00d42a082511b560dcc1b48b01179a08447584daba05629140308dc69b4744341a282f9157a0e7c8438b4f20d2291486783bd00c207641088b011b46043c6da4da39b46377c2458daa9b470dac38b8bcd06aa0abc6d9819d1b45390e126824f001e1504119415f980e057c74e4da781ca29120afcda7006e057c0b3834682bf2d3c1cf9069148a057c55e8061077a07640ee81e10422056400c80871b71057e0af8fd09b4f421c6d3911117b6390c1b8836516022f341068eb1830606e2721ceb51d62122c7215111a21a369a724ce451c91369e55e8347221e2c045a79069148a01846d38e9f1d5a1c5c7574da78ae208cc01a8da6a21f08447e8510d842e3f42885c04f220e09422ffc5f50bfe1552162c783058a07d2884c0570b1e0fb2883c0c70186008a882c54d0036)) (q (ReplayFast.packedGroup 6 0xd7c5808bdb03fe46745808453089a29145f391990182203c2069190876b2c048d38bff02b21e8460384f703fe1e14601835f076a14a445288a7234a225c82488e10bc617a45c48377179a421c0ba86f30352423c211842907fe238c5fc84d10916120c7c343b582b20ed48d38bff0ed2300c229844d148a2f9c06091a30891469e0ac8b4f06be1e7c3d68c0717b646b48d351af8bc610a28d6c509042612dc2548abd17e20c74101812b11f2213c130815502a2016c030810b148a06ec0f280e2a34f300c0ac87ad17b61e7c603835f160207f48b98853109a21243fb88e1234e0d7c6d551ab82ee13c48d4c6f1099d36ae5808bdb169e36ac55e8347023a0c7408784f91ce5469e27284fb17f205dc37884cd0352120c84751a586be45c28d1c3f501d14686522919f88a614aa8cec4f522bd466e58084f523332f6c1af90d6a32f2fe48cac40d09c1464e5db829704fe3b1a410c1ff104146462758bf8a31f03048c6c21b01cd462e280840d0849462610f8530a30b13cc8af5183957a0d1c18e8ef08557083c155514d88220272487cb89179a17a48c1914d176e243c52284f32309461e2068446a30b1e248b8906aa29b1bcc7fd861904fe23548288841229a0ae28c1c2112303114c2268a4522ff0aac5f341d58de61c840ea88f720a20ae28bec10f1cb145ee47f9037220545e61f28444a2ef301c25b821f157a14c488d84a903f213ec8bac64d17e22fe43f7889722911d561af8ef50c9b13ec5fc817722c1191e32687550c8d45ce0fe916ea2e3229c45588e111b21c843ad8648a2df1e5c1d642ab8182039a0acc2ab02b20e242869087045e15c4214516597b60d7c1058b890f320eb442590511806039c05680bf176e186413f82b88fb71f6c429452f8f320eb2155c2ab160214bc27a8bfea07f00d411942ab960214bc5ff8159207e0aac5224821a0d6412c0d542ab83fe0d7c8b6915f17b60e141bd8b89179a02840ba81ab0fea41243ec8821114e036c155906b0162178c8b2516d889e114c6018be722d718147fe503fa07e45a604080e4a2cf14a481b8828a2c706ac82488a72205457e3cc83ad207214a28a5c0b1087140fe580852f17fe13d45a78159160214bc5ff8abd207e29148a580611ba6421c01a915f0851452e0ff8743229641ac6018525089e458a8b2cc0322c73ff45f3514b83fe0d7c45388b1209221548a58bdb06f62f340ba9161821e06a28a5c799229540fe81f8159210e0394214807922bf183c116503f957a2c042978bff02b21d0c27281ff06be14045fc8177021e06a486b87ef20922f6c42088a7070a0dec8818b89179a1d443ca834f180609fc81f452f896e14ba8adc6ff09c144e642a88de8a5f2c045a7835f157a14bc8ad9139148945763d88858a27301840fc911b043e2f6c18e83a9109e09842549138a2b713948acc21d0a61455e01a91288a5f056455e8b4f22aa087c5ed8347063a14bc77a51558a0e14c21d4c31d0751454e8a1852aa2a30c3c0aa514f8fd6214a8a6c1cd069d452e18e8856a29305dc378914788be13328a2c529228740dc46e51418c4e0b2a89fc631059544f630f82baa2771bc4266513982aa04ac5f85137911e126a89ac8e1120544ce390912d91c2229a892cfd701b9415e0959056a1330e7c84c4159980e0d7c0ac8bdb225a44940ac8bdb225e2ffc60384f306be1e341018b4f063a0eac898c853206e43fa897c2130a1214c2892c159224a2f6a86ac6251f8e435440751259602301c1af9125225b420455e512b806e44a62b58232a24b07f43c68b4f06be0c741d5884f04c244945ff84a917e2043c893c12b02a144961af878d03fa2d3c18e83ab1f9b214c81b84f721fd05660ac8c07223e3f32891c8b7114944860c28bf89f9b421c5a78b01208607dc0ee821f0436085c5ff8a45157a1e2c27b8061220622ac3ec9121006a0fec8678233045a15c41568657058e300c5db84531f9944866e48dd32106376408e848b1b51447e1089042a23b012402581f4a237139429851198f72200a88bc5650b81444e10b9042a223075c45d51098c4a1122879c017010d43c62b290da82b3301c1af815917b642041a350ed8c4a194a86acbf907fe42c637888e2a0fb02c406e47e58c4a196a0acc1590fca0e0c83e909f806a08b283ecb4f07062e241bc822f024608b42a1857100220a6c83e50978f1613dc88147e59602056460387e502ce12c425b832d17e22ffc5e1868d02621a943c581ff09ee440c454888f0936117484390d9090640ae23f8e528fcb0c3c5a78abd0fca08bc091822d1712150c2b88011006a40ac14c907da0ea09746ce8dd7054a36fa83ace1d1e920a94764506f8c4e0b22836c1070cee0b9a0acc30f02b1419631388eaa0bb003c00c8120a0af09840aa504d8e3e157c39042c5874a0b1281ec4ef21e52076112881ca077425c12842dd87460b72802c5112009402e1e1900aa06b1a6c8785031874a427a817c1ff209940761e1905ca003144c86a45278f22149a7fdc78920dd3f7601690009f57157c80e4db3872e40ea487c21120e924361d08db29217144c87646fd8dfa40c2484c0911fb924161ce90b091f7146483e48f9872e41b247ac3c320ad23ce152906491d71eac32c48e38a2640f246dc1df1ff522fe3d4902e915f0f1445f48a38f3240d2169c22705a5) (ReplayFast.packedGroup 6 0x2c043ca917d034a0564747821b157a410c187832b178604a430a84f51e6518560ff84e50a5222a4087911a834b09940ac81a5059f300c30291a0834b185413282cf17fe2c041c78b89148a02840fd835f08a22f9c2838821096e2f6c1c58abd22e61c044298f29021e1fdc5fc81770349185613282cf17fe1e7c30a482184ca0b3c5ff87d78a0e1e7c8c442cf948a09944108c030f3a45b452282651042300c3ce86051ffa2f9c05882651042300c3ce851116020e3c5c480a103f605641af80db0fae1f6442088ab10a214bc5ed837b1d1e2f3455e839902ea1ef4092812b02522fc45e1852b0d6e0cac1848751059e0d32410cb0106be0e3c5c484f51041460e82887d6a2fb09943b487a1232145d60f5816c871f09941c786072342056230acb010a0e18528b8c79f2305452e8a78154a0833f54185438f906e0e3a4d7c0b908750e3e6018b0104ca0dfc5e68175070a2f6c0fe835f148a45cc427885304c21fdc1c7879f0a0e26bc298821909522af45f8810f0256069406b814e935f2c0430ac53104322af408e917c871f0d7c6018b0104ca0e145ed8a4503fa2ffc27a89ac84cb301c580838f17fe18541ca8b89135e300c3d5815904ca193281ec70b09c5099627b878b02b240f42278264a07b02840ff835f0a52229c45590490fb24102747c217066e410a4d7c4f702b20d7c4108a45043626bc2268be71b57020c82f49af86be13dc2f4878b03fe45c4294482183fe114c050906b104222ac0e687d901b521ee30185548c2b185443d8c028d471a94098849c8c3b182432b42838de605d41cc84f70f1607fc28888a5114e210482488e1069e0d340d481ab0e421c7c826808d0b8e198c07785ed1192205c07588b305060b54351861d116d18565808c07071e2ffc27b81ff02b20d7c30a8bdb0c9a26b6229915e8c2b056430a864d876a291230ac377179a1bcc0ba8399074e13dc3c581ff0a22056412b835f135e26b4229906b114a229c420904911c20d3c1a681a90e42423c82685c70cc603bc30a864d1076043c1948ef0917f04dc184461581d622cc16a86a30c2a22da326c337021e2af21c7cb0102b20d7c1c78c030f5221ec1ca839f043e22fc298830f066e0cac2728abd178607e4326487ba36605621c7cdab180e2c040ac835f0f120e3c5c483950bd21eb410f9043066e21ec522890f8142385a43dcb01157a07e410f87ad208623ec08e890f021e3a3a1c7cc070f1236ac580835f207a2f6c1c781fd22ea29148b98853109a212443d87f711c245dc79984f117f21c2c0c78f2909c22f9c1ff8617229545d60fe8789043a039c05680bf01822edc5f3861922ea45cc2f18853109a212443d87f711c210e48bb83ff084940f63d6903ca36f1c140c382df06b945d630c9174a36b0a1c1655175a2e644e43244dab960205641af8837148a07ec6d58c030f5246843048395073e087c45f8531061e0cdc19584e5157a2f0c326c64d0252043c3f9911b84c205426d5cb01106e29140fd8c0706be36ac1ca87ad043e446c29884b7095213ec8ba8abca163225c3f74dab906e29142288be7180e1e2458081fb06be0a7c8da87650ed21eb45ed838f069245cc429884b109a21243fb905111c245dc7948bf909e21bc46d585e30e413ca6206818f09c136ae5f390b11e8a3ca440784470c7224240568daaa36b1e2458081fb06be40f45ed917310a6213442487f711c245dc25b8abd023a043c27c8e5ca07b05641af821f20860ddc29884b709520cac5e684fb157a2fc45e18bf9021e1a9481e51b38c1246862de8656a30b10542114837876a05623f2c7f912010ed604180e484cb2f9c0fbc5bd0fc905661da81f70f3a05620fbc26503ee2ffc8d08bdb0416301c1af9184860b05f42674265a36a07dc5ff91a117b6082c603835f0a5e212c8288265071a060c1828a45089e2f9c8d984e509d24692182cb4f1362083c07280e7015a07ac05f80bb018202f45db8be70c3e0aec03c8081046e08e4011834717860b64182426586be07dc5ff91a117b6082c5a7852f109e20dc1da8c070c12056432b87670b260994522844f17ce46cc27284e9084a10345fc51b3a34246ca132c0e500b609928dac1f717fe46846038b0109ee46ca858c3ff081a42c45fc51b386be07dc5ff91b1a1ae2f6a134c0ad01820ae430f8be684cb09941348237061e0c741888abd178646b609b830aa34f013412851a597f21c2c8ca51a1876a1eac0ac5041a08206aa8c1c21d22a945965ed9183169d1f6e2c282508eab1f6c1d643a9825605520fbc3b50f522d3c1af87550a162c0428391590a6229140fb821f04322f6c55e831d075201844278261021e055a285c2130a1614c23aad1650ea945de27284fb17f205dc37884cd0352120c38f4dab85722eda3aacc0717b61e345a7835f235a2c040fe84b7075a2af41a38853063a1fdc3aa84e51b5545961da87a906be087c298850922ee2c0289bc1c703f22af4256832d17e22f0c22f91490d4a44dc44d490f89f62fe43788509160213942f1872101ca23fc0b587f70c9a2af21dac35f1806243c5ed91a717fe082c0ac8785075a214c81b91a1121e469c5ff8159076a1ebc1c08bcd0712083c8b2490f876a469c5ff815918060d7c3d0838306f2243c60351a38ae208ba8ccc18509c10ed68d38bff02b21da460183b52323))) (q (q (ReplayFast.packedGroup 6 0x3fec5c451eb8a86153c34751dd8aea08ba7fdcffb1602027c0ac90711e060db45ed42699ff6183c04f8b0122e22ffc0ff815920e2343c6858f0301ca385c15a8bdb06c6067413e80350f322f3472c91dd050e2edc08e812104d208547f44ffb9ff6301a8c4c6eb06b53fee7fd8b0123122ffc27b8f329ff73fec0f281d901ce027a8f4c03523af15c411a51378c12243648691570cad3fee5808ffb09ca05640ff81fd17fe2f6c27d907f226e2fe27fdcb011ff6466c8c48bfea37b46743c68853109a21243fb88e122ed46265808159237a0dc48c451bd82b23c0a7fdc09f114a22c48288855233a2f6c8138bb7013e086c0ac80e720d23c0c134876506d609f47fd51bb87d211228b3c27d06b5191e46c8646a2bf2264453512188be132246ac3ad03560a4e3fb8852813f291404f8bdb05262e240ac8f0306da2c041b78c070a162ffc8de8e17054e3cdc8af860b23820702149c09f148a23541494ffb86b62f32486c2790cad23565ed88d517fe142c10981591e06301c1b28bcd0a1242b246ac1591e062f6c4d888d5176e24345e68365180e343c0ac860f0a1a3ccc214874d0aee1a3c273866b0a0a2fe246acbdb0f32385c8de8159015e23546018ffb0f3a181c32c82b50c261dc413e874b057213948b34ffb9c2e46f446a8c0302b23c0c60386091e6e1c5c3468f38906f1e74303902485272c0404f8bdb02b23c0c1b88363180e2f340ac8f031602385c0ce8e59006e04840c380fb2175027e522815920f22ffc04f82111ea6472c7e88c0718061d9441b8b8923ae17a47818bb71e6e0da45e6818306b60a4c487c5710c2120de0ac82112396300c7a9907917fe3fec5db843b179a301c890906b114a225c7998c070de60564781850317f21a340be84cd1e7211fc38b8f11083a3cda04fcb01013e243c41b51b584e6196a41bcb01106e2912487cc0302b21eac1dc81591e06385c0ce8e590c12195c471c56b04ee418204fcb01148a027c41bc90f171110ee8cb82871fa207640ee8836813f2c048dd8bb702b241e45ff81591e061e5458091bd1c2e027c0d1819d20d6396445288ab10ee225c3ec88d911c62f9c30b80b1087610e4325864901ba0ffc2ac85e30846421c08e8257028a42d2471c4470c62032c1ff840d236a2fe45e686f911c546ee0ac907917fe3c0c3ca8e172376068c8354077841e01dc011817f022a06e28f3c24b05b2008a8f2c7ab20d10d3e0ba834ea3c705fc0c08022869f0dac1a751e1863a2af28efc12902a941c610d9070a3bb20a48289037109614a40d1852ea3b706140df48018fb220028ecc183215d0efe1df8156a3af1e5410491c309e641aa8e1c619015e229445590510fb2236483b91c301b547563b3876f0e953f8e3ea88d0921b3f8c0ee8183121a3f8c0dc80fb006e441a8afc4e50a1a457c1b78c06a3a709bc80351d18d5e1e0a8e7c61f0871473638283590ce319c43c151cb842247263d58fd0a38f187c15c51c5806e42928e1c2a50c91470601b82349fc7060c7f151bf805e02a28dec159040e08245ed88dfa0f22ffa46acffb17b61e5430c91bd171246fc32488d511be414442a9077054214ba8dfc2a7054a14bc8299076a37b1e540ac91bb0a553fee7a98c0704221e540ac912120d622ac8dd88d91ff62e22890c15909ca13a489081bea377186445288ab20a2236483b864904fa178c15a51b98dfe13f43a551a58cce1a3a8cec3710f1a0eb2141c36b0505466e27b878b0a51465e14387650ed20d6c0f291b4a31341e45ed4fe3850e20de8da877106b50d3e379834e90431ea429842cf8baa0a5a0acc83702b1069628e8fe282b30b3c0d2815923222ffa326c78d231105663268a45089e2f9c0ac8821180d05660ac82cf0b7a18743129193034a1c3c1c68183232e46940ac82cf0b7a18948c98bdb06be13a486b519782b20b3c2de862523262f6c1af84e521ad464e3d5865a8c9b0b3c0d2864d23231ea48975189875a45ae390915391c22132326ca450c9a2ffa840c117022a008a794c23f061607ac7e7464d8c9a2f6c3cc820906be36ae8a9852e90430b3c3ce916a8c9b0b3c0d281590f560e0c1bc8b89179a16f432d862710410b3e0ac864d059e069428482131b5614c43d68bdb072e1e7c60387690eca1e14601835f08a2081c5f3916f210212a4425884d157a2fc44708515025646245c4838d0bd23ca45fc86f109da1c828c4c841034a0d7c1be8bcd0de646243de834f015a02bc13e82cb176d46260b7817d232d36ae16781a51b56142e3cf850aa2fb142410988fa9b570b3c0d28509042614c43b28c070d1a36aa8b6c7d5100936ae7998f3909da1c542428bf91e6e3c440c2841909c10b3e6018bff0f2a36ac0d282cf070e2f6c105835f22de454e42990370a5544ce0c291949b5706940ac8453089a29145f3820f1b550b3e41b82ce935b454c32442cf980e300c5ff835f148a08241678bdb09e626b2167c1a506be0e0c1bc8b89179a17a437984f3059d21462958615877e0552167c795226641aa132c7b71195069613281a5059e0e3e8b88bfe859f09940ac82cf071e06940ac844d17ce020c06080e90436466a1c7c38f17b62c040ff835f23390e3e132861518060e3c1bd8bcd0f3a2e243028659204a208631091928c570b1c166862b0535185658081ff06be18548ce8bda8c2b) (ReplayFast.packedGroup 6 0x15ec8505211893e42f2907c0fd023d483606b89faa41715140098232a41319ac8655207a40e0c4418b8ab0a40f2a5c1898b46a40b00d42ba8232a4070e8c1d2804d0499480630c8648a3ff0e6437988b6a3fb07740f281b888d711ac25351fb8f563a3a338c6750ce11c863798720a3f3077440751cf8172473a8fbc7670eee19528fac095084510e610480b1087214aa8f9c217076d47c60c7870b09bd3f363c58fcc817b02ec05e8022843308648aac79f22a90d360ba86f3069923ee10f88faa3df1ad418651ed87063f428f0c6a502620bda8ecc21b23970ce48e551cd82561a6c24d51cb8f4e410a321c8a9115623a446c86cd0ebe190a8b1c1ff02ee13ac8b151bd8286129a8ddc20502a946c634d86c882ff05fc0dc4101820a04040fa4851840a21428c0c3a1030607d28b2c0c90c4a46ea7e5c18306b5311e0c2841309c1310e3b287050e123f2c2aa4a7d889e309a535ca6b18be29f42278c4694d729ac2298451188529ae53c844d14d52eae31880cb08912ea65d48baaa29b03148a65159882210825d4cba908a628ba0acc15907a944fe2ea8298a23b0e048ec511b830642ea86ac66d0d1d3f5e10390770f2e414442583ae81b73f5c06d5033818e092c16648019002036a722c043047920e63188e448fd71fac41c487989e640ca21cc43910f222aa856c37d2159423e27982051f99417e07d82e0a067423c896906a9f9b440c896871e83ab09fc0ea4fb7a20e0b3275ac3d1079e1372722c0cb0599301e2068c069be3300c0aa4c078eca1da427081e5101d2e2619590430ece1da45c44c0384c21fea5ffc16702392fe62ae83d497e3010c2be91188fcb1f9438f4be782ee13325edc1e509c12f363db88b4969f08fc16482c70eee2d3a5c4c23f059a2d3e0f5830a88770ddc21d4a45819644fa297c0a5071f1f54431426990c60f520acc59f00ef1edc42d406f80ee01bc52240778a5e01dc134838f169e20845ff844f17ce18940ac8c07179a0774108844917b60dbc5c4860907de10a20acc269071e2d3c4108bff02b22fc25e6c269071e05645e68b4f00ee09a41c7882117fe113c5f386250a5e0da41b28b8917b626c630488ea8a5f14bc037c269041e0e3c0ac89b103823ef40df806f01c514be134838f169e20845ff8159148a14bc6038bf18f3a181488d87758eea1d2a297c269071e2d3c4108bff148a08245f88bdb0a5e214c81b84f321fd2fc61348eb5169d20861098820969f300c5f88b4f18060e3c134807702b2114c5ff82130a1614c460387ad17b60d945e6d0ad17992d3e6018b4f17e329145f88be704d2083c1c781591362417c0e081bf00df00cc03791e297e309a4107838f00ee05642268bff22b214643b681c11f7a12dc7f480e30066047a5a7c38f04d201dc0ac89b108a611445ff8be70426142c6f88531180e1e143d684a917b62fc410383ad10a621248998bf90de2117c2768f77099a242c23b816f06b22f321c7c26902b214242868bff180e0e3c5a78e45180647945ed836f23793916134820f21a92d3e1c782690a1a301c346850917fe01dc5228453089e300c5f38fcd17b60dbc1b28b89169e2f325e1c3a123992ede019911d00452d3e134860902b226c47fe82b50cae465c7db828f0ad616f42d38bb70aaa2d3c11990870cee0b6c01b90d91786093c11c8e449f9b01dc134850917fe29142298c031d6b05648e5438f84d214245ff84e5071e46c2665c3e508850e3e134850917fe05641c791cb18052c060b18033157b4474043438f8422460403b4269960209a45ed8ccb17fe0e3c55e821d0a621e7c8b28c0699972c0427a826917b61e6475a438f957a332c1c78fcd18062af41348bdb160240cc1b691bd971244dc072503389ca09a48d84fcd84d22f6c3cb8ccb09ca141c5ff8eb5957a2c041348bdb03fa440c458885520660394041808123c22d3a665cb0104d22f6c0fe8c0706e213948de8eb4957b09a47e68ccb148a2f6c0ac8abd18061e74302874b0e9a1dc437d8653232b159c3474abd960201dc0ac89b108a611445ff8be70f3e14c425b81d909522af408e8bf1021e45fc5fc84ef08be39dc749836308ee42ec5e6517f8dfe4652665cfcd148a09a466551778c0e1962665cbdb00ee141c5ff8453089e300c5f3879d0c0a189488d8653074a0e8c2de85a7176e2f0c1a0824f169e0c4411c8cca9f9b301c7e68b0104d22f6c8b2c37109f205647834fcd9f9a2ffc580826917b607f48ce884d11c2214c3fb88490f1a0dc48bb4fcd960209a45ed81fd1f9a467246fc3e9088909a60ac826911bd0efe0ff810f077e4372134c26902b24794601821b21ab01dc226917e84d32c04522826921aa301a7fdd049035509a61348c030f560e7c88d8bff043e3fea88dc07702b226c42278be70a3e189430286530b4e16c48238747234a1e0a86ac269180607ec03b8ffb03ba087c5ff844f0f1613dc5f390d52153225c45291029ff709a460187ab02b23f42134c1fb00ee05642298bff043e41fc3d685310a0e13ec18784b7095213946038bf9157a2fc408791490256446c44d409f830a13fc0df4077813e09a40ac89b12152039405d80bd00ee3fec04191649ff70564134809f041e42a40f281b9136202f405d80e500ee2af40858fbd09ca016c83c9069076e2ffc3c2830f040a0efc294426984d2)) (q (ReplayFast.packedGroup 6 0x2324898c865254902de46680a90be2064c05b4ce58066431c08f4a758afa010c12e823a94e329d422f8a709973023c2ac90131fc6406a629c5590a32147463c8c7d18f6023c2e2863f2026232446788650fa64a9420592af089e117c6294cb7836e146428d92f09967175414d4ba58a32146c39e850f032602a4914808f26263392532c20b0f3244c41d743c7974a29946608cb9198a0f1c2428cb49957147428f857d0af632ac8608cb6878f34741e38cbd097e32ec0f981e10a36147c1f783f9196e31a407192fc878f0f2c04783c70a3a146c23b8cb320e611c4113854b01da00641fc882d18d232dc65d8027085a0114533c7b510ce4a9a532cba503e614640f0851b0a3e4c6c21092d526420fbc1fc80e3264a35e46af8c7d085a035c53384e714c94c965d2931b08424c8423d8d7f03e607841f783f91ad2038c5318c86a647059c8625321a5aa35b423d8d76a63f147428f857d0af633348608d4489871f3c05144c189861304888531d8a3a147c66d90c11ad14c6e96a8d831ade07cc0f0931d1aa235ec1fc83ef01c64c6a98ec3d30841358e28e851f0afa15ec66b90c11ac52e966588ba508414c5e01780a904d31f5413451438baa18426b5d1430c912e9621292d103e607841fc80e3262e35b46b78d6b18f22e9406b85190a3a117c2738a6ea62f07cc0f083f901c60fbc96893171b0635ec98dcc8114c6358a98bc1f303c20fe407183ef25a2146428f8ba5097e35e463e8d5f01ae10b42738a66974b07840f4851b263a2e9498d81bf262e2baa5d2c5190a3613d427c8ba50c1e316298ec29f23894c6e28c851b0e7e2fd428d931989e62fea98bc5190a362cb4279860f16614c5607d82e6a6270abc8e2531184ea40fa987c575261b00d411a530b8d8a23a445c4a6381ae10b45315309808e15fc1f053078a3a146c23890730032152c4164a638a3a146c28f8a6308be2992982c0fb006e047a981c1b702394c060c9811ca5ff04ac102878b0fce440a97ec0d7085a29927d5c2a51f550cf60f992f90efa0b2c8038575006e1e040f787790a36147c090801d003203ec20a85490a9e40ec347833d02ca09ea97dc2b523894be628d851f25ef026c2ef8414a5eb03ec979c66d05cd4bc63a0850e816f1c3c28740b5816a02dc3d852efa58a06ea976c51d0a364b32975c039023d4ba607d811ea5cf004420a51c78172471a972c4b90d194b8e3be876b0ca94b8603280a325bf1f443e252dd8f2a114c83592dba286192a96cc8d311854b5e2b89060a443488446252d58a3a146c967509181f64242969c48b090232a464e92d18cd641ca967c0fd08e14b361e88476a59715c481f52c9836e143a963c2b323454b1615992c38ae24702391c78b0e454b06385818f06b54afe1b8836b158d4af610b833b20854aee28884f30cfe149c86f86c8a57301dc2ce52b7808e08ea95ad01724754ace0a284baa563035c05552af811e0292956c08b0f614aae0b4815d03e94aa60c284e2a54b023c95252a78af601141f052a58b8a102267fc57b19fd426e2e382a521354a8e17c8252a5431c043a3529f8afa391294ec57b0b3d4a6e40487b4a5330be417252978132026c1ad51bd8d6e46f27edc08f0b8a3f6c2045295851a062c1aa529389a2432a948c793075649f4364528f8dc2420a946c5670cd61b7434748d583fa2352920d24111754a2e2b68690a513002c16b52878b8e17c2942c36516fd4a0e370868ea5031b84346527f8f261b241d7927d90aa23c2419c83310092e6e1b88b9aa4f70e841d1839f17762ef41b18af08f7f1efc43152798a720b52938c5c70bd949b61d083a32459417e1d083a320bd3eae2e38faa99ff011467f52038af63f9e31f859c9fc3019c7c2859c9c871ffc44a91cc99ff10b41f04cc7998e480c7218cfe800b10b40028fe71fc1390e6368027191933fe721926d24e233fc68c47cf8f9e1f0c0334cff9a42331c901825724f223143e48cff18da3234022924300cd33fe663923f19fd49e66638257247e33fc2bd85590b3a18fc68552778af61672927d24f119549d62ac857b0c7e167413285eca4e3390c938926d1a3233e420c8cc72406095c93a8c8d198e48fc636924300ce1f043d98cff1a16340c21688aea4eb331c901923f18da011467f52739fce1022721ccc7074a0e8c7215271998e480c66383d324da48fc1fe526f8cd642da514c313145149b666383a3074a09bc7f6526b90d6200a934c25f0056218c42d87cb0f6e01a418d90a0a4cf0c6c1908b8ea4cb1b049095263855e48ba901c26d240549867ff8150a4bf15b439e8688a4bb13442375207a40e2d0a92dc04500d14966360806ea4af153c3455219828a486292ac66b2179494e022814d00d1494604680a4a49f1edc2ce524d8a920952925c5df01360a725e6cbcd0b3d49262e388b2a48f1734204524584d64182921c0d71a15490628b80b903ad27f64fe831513fd48fe1d183a5247b163c02b825487bf15ec1ef523b8c7e17b291cc0910b9a102a91bc08f015148d63358688a4670e841d181070cee0ba2415c82b120d48c65cf8313172548be1d083a5059d48b633682e2a4570d8c5e75229811a02a2913c70f0d21489640783eca44719ac8ca522190c20f5290fc73d0d1948760ce921b95ea2bcc1b28b02a4331aec1a152178af6485602283e2a427) (q (ReplayFast.packedGroup 6 0x457c2924cd383fe06a2668c31506262b72666c791236132ae458885521cd329e6bb92f919d5328633182d4991719b43454c8189721a3a637c59308ee02da635c57504d608ca629c79122c524a62c98477000a322a416c5190a3a1b840b584ba88ef20b42c98c531252042c28e851b08ee31bc2458f7118d6336a637c51d0a3633346a68c6b84d611c4905907298cf15141194477821607bc28e87790a36319c66684771a99319e08581ef0a3a1de428d848b1ee2336c23bc3d108ee41cc53383090a9632aa494cc53105a33249688d4d19aa15740188c67199e34e40858c7d219a24a2633d2d1090e360c2ba80310a36147c370826b14c61a34119822f0a9e1cf4008829f1b1210549698d6d26260f52629c82d199212042418ccd1ab6333c1ed8ba58b260ff2531c575250524a6862825f029a1aec85a482d8aee0fe42c98cc91252298c2f192e325a207cc0f08ba518d63354669863f01c620b46454ba58a3214740858cbb219a12ec35d85930076298c2f192e325a232841e98cad210e08d412b829f0b3e23143e48ba508fa31bc20b8c8118ce00b46294c81808a00a492d8067029a425469b4c6f9a7629a46404ba598de34e4534c02924a524a66648ca10216164c6538ce9090624a466b8cbb14cd24a60858593082e10745338cbb03e607840718c6b19163344014892894cf1dac28c851d0ef22e92494c08f0796332449480d71a1d24a6022877d0ed6164c32983c50a3a146c28f8a691b1235f4238842d01da24a45334a69878a32b428e851b0a3e17145348d7908ee11c48398d2f01da197c113911899d31df40f9876b03c2147c2c98c871b2e105c20e8ca901c635dc6cc86531afe035c534c42d0c7e29a2653c10b0ed6146428e87790912336c65d8ba5a19a2e92650c10b03e607840f4851f0ab2156c5318c871b32107420c81bb1952365c6bb80e319d235fa531c1f303c24b446a88ca1082e10746538c851b1235d45318d7c994307cc0f08c811b06364c20c8ca11ade35ec531c0e314c5354696883d3021607cc0f081e90a3e139423e8c6f1b1210646bc80e3193a06ec6b68ce9885a035c0cf8a0c99cf007420a4cc99a02147c28e90c11991333e1369204998300641724cad8af632b498f83ef1a0132ee1359086995b15ec2be8cbb09161204656931c9977164c05b4cada5a232b265cc85d0bd723342f54cad8a3a147c66a90c11abd32ae13690c298d3042c05b4ba58dd212ea467c8310f811e06370932287e31f2c436433d844a156492440b79922001600280b7083232c41f8851b0a3e174c20a80890832106c97c8d1d19fa2fe443187d5258a2e940548cf70346345a05bc0051a3a349419e878125f232b42ac8417196a00bc05b4781867a001497c8cad1a4a33043c08cc5090a3eac65a88cf07f21f4c65d88f318d11e0668e8d25067a001497c8cad19821df40f9876b03c24b4465e8781196a0fe43298cbb18d2038c538c63f105b035c53847818aea171c1528cab0ab200bc6b1900b0cbe489a19ecd1d000a349491d833d25aa4be43c08cb9199e20b46734ccfa5f2198497d882d19d532e696a877303d2353433086651ab634b465b835b25e91e0696a855925f21e04671931f1a9a089415285c707924ad46a54781a5f21e04416c02f0ab202de1ea85c7054a023401780b68f031e0497d8cea80ef01dc8504781a5aa11fc673433da4764be419e8ce919c64b5423c8ce68af322f42cf433da47633f468e923b25aa35442bc85c7054a15641e1802f1972358c32f833d08f2363219ec575067a1a422bcd2f91a3a1e043be81f303de1de428d851f0af215f42bd931d0aea0cf4348854f0cda105400b882d199e0b2c81d4d63805e0f0c2e382a5044a14fc80a87d109f248a265cc225006e347428d851f1ac6365c2ba833d0d22197c2a7853f082a1f4400e8cb89aa33544242847f1b0535462e382a5044a15646a6931f1aa20f2438a8661202948ee990877d0ee61dac20b87450ca615dc01b841725aa34742ac92f9210e08d412b829f264a33ac6bf92750b8e18fc91d857d249d4c9699285c7264e35e423d8d7aa64f156431f923b11961edc2ce8d630e2a3012992cce708f633a293acceb1afe4c742e39274a64315dc01b851b0a3e105c19e86910d1a153c20a801d0972047a19ed1c50ee61dac3a58389067a047297dccb725f532e69148193024131e612b9086878f218c3ea925084d306dc0b1811c800b0f1c134802f000a107467e4005804e00bc0028d5707f23212002cd1d07e2009c1fc8c79000a31ea637cd4d07f231f21f8c02f19f90016013800518de0fc46804a718a3a146c5384269997209a4692531b87f2108a97ec29f25852e9667b82a119bd09a61e38cb1083a09a467e92d517494b262169308974b11fc6894269997232c41e38d1d1a4a10746958cfd238a0a7c2ae8269174932e66588d1d0efa1dac2f1865519724b546838d13259218fc68752c98b8a023c2ac851d006e34ac852829f0bda2324432840b08be2fba65cc3c719624bf46838d1d0ab2146428d85c526264c6c65c87d511a217c47f2870f259233da65cc039011e1df43b585e30caa4b5468e80a9032615dc119811d010a314c65c8d0ea63734742ac83d519f94c4e2e2808f016f146428d886310ba1f5405b52fd8bc632c414f8037046a15dc21152f1885a) (ReplayFast.packedGroup 6 0x50128b0c6970d3245b2505c4f922c128265048a0b06d629429fac79327e928261b283711411503e23383eca81b49f48d8540b840607e45055409841614aa82ad0551019501e470871ca80b183c3a55403820e11d2a00c06f14720c844fd53ff947201bc18a8a34a67b1a7418a933c93fb4ffc4fe8321063629229ffca5f140a0c4c52653fd948e0dc450353fb83b214c29fcc3e900b14fde82181db06154fd63c38c30a2f713dc8bd53f3851a02729f8c79707554fbe184827106194fb604b93e0a7d72c5c60a836b18612b7e9b48adea7d3161c1f653e797a62f1c4858bd4a7cb03042224c2d8f221e4c616533d8f264cf2607c69b0d3a303a9f1c20b03fe081454453e18bb20a729ebc01d05cd30ce2a093d6982f005c00782451faa016258ccc3316320dac60b53dfa07609ea16ecd9305b94f764cc806f064224fa9edcad103f22c5a9ecc2b506b20a729ebc5430c654f562b09326a79b1dfc3b8877d0ed24f32842c66d21094f4e007801101994f462ec8298a79f0ff425883eca79b163412a53cb89ea4cca9e4c00f04694f1e0ff9338a78b0b9c18653bf803a046a9d8c31b277d4cd60ed93b091f30c8447c532b8c0a4cd26b7c511265635ba9e1c3d123e227a29e0c2092671498693086cca77f1e1c0fc810f0cfe4ee289ac6f1226943be08790ee8fd71fac8f053bd847247823f5c7eb23754eee104844f0a554d562a5854f0c651fde0fc87f7075523e6087820306e213e447c87f7909e214c13087f726a94ee6094869d270d4ede118803501c94ed6574836316f904fe1848307027e09429d9c18b05314ec60f580e6a75f07647e853ad82521f9a9d5c6050cad4ea610292b0a74f173c30853a5a1be1b2a9aad35502a14e8e47b871ea74314548a486f112072264481539f8cf61242314c62d0c514e763c3867f0d914e6e0a1939b23793ffe7ff8d7aa73719dc186539984820162933c23f066609ea918d26724612e261e886770aa9236e1958b89047e236a4bec97d0aa91f9e102810f0fce43729cbc6f902fa13329bcd379153d1b3e335868e8d971b3c3a986caa72b061423a53938cfe1c7a9c8c1ff14154e3e28084e0a71b024c14c517ba2f61c829c5c78b10a14e265bf8321153d4e0e2d8938291cf239c3645387a4c21b229c2c01d003203329c1c6010cad4e060a1830c8e4745ec391537f8262126a9bec74311f54dee0878afea6f3043c5745377865e1ba29bac10f15e14dce022921726e30fc4033462b802218aa0d7c86b035d4dbe3c584f322054db61df8b18a6d7117c24d536989ee0dc499953678252214217ac12905e91ed603387c30f694d9625490c091cf238447353638f2a148a9b0c4fd09c14d7e1fe84af21814cc6022933124ed4d7634e831b0d994d6e1f286329807300c0a85359831e061c23a535782860c2a95bcf530d19071647486c4835f15fc95b41ad913221320abc1ad038a06ba0a9c157038e054a9aac1cb03514d4e22e8490a0ab05cc3dc4be5a18241541634b6397ca290c2278bfc96af2d8c18a8b56a6a301bc4fd831b14694d3e2728428a69b01bc5e0831b157528865108a1d143f113450f534b84ea427a9a4c5010e894d1e0c7835ca68b015c128505ba0b601b29a1c043264d4d062be8a75100e167299fc4b5096e0d0a612cc25089e30b299ec3ab24fa1b3299dc12b0252303a99cc69d25614cde3e08066a66b1dc43b49334a2231a74094911090d720344358ff895430c54550435386a60a6a99ac5070e894086810849ca66743fc81c8856a6633e14033532f8436410a996c57d02b14cae37c9122a6532e2c055c67f00dd029e34e86cc800702ac00180a6a64f00ac9934ba3889e2e8a993c067264b416c47a532391d2235a990c2c10c654c7e10780e8919f233c033531d8cc603bc16b5313805e4ae695c83d48f7f1efc1ea52fb8afa167297ac037045933060778ca085f30be466092a2a5a7239436452bd8c623dc20acc55d02b1310e3b88c42903b0a9440e42dd8aa60b72292c4e70a493f9e2ac8fe6a57700bc1ea52b18f0e4aea847c027256110e622784389b671e2c84745818b0236ca6b7c1ff1add33ae1048ceaa40715649014ff38ac23fca809c559202545262779148a00313bc80045278a22149a94fc7ab2085364e09f8d928d5f097494f446b8d5e11aa1a6c36b0699311e2818c46a33b07f48ce409f8426027a8cdc1ff233545fe280917ea267140c89948578f32215a866c0352199336606091088a0b146c28249299252336295ac1d903ca039a941c38d24eb0e540c1835ca4a7157447a524f806e06dc09052499fd2048291dc4e721fd48a620880c50889489e0198165023d482e2c085830f0547b610891ec85eb1a7417a51578ad609ea410c4ff1041433613c9058a0e7061426f50718eee1dc433c90e49f571c0c7d5500b83c6076c0dd4fab830a119c28184de9ee3175c20a4db38b9e15942aa4d9780a207d26c9c2450615362613c91569b0719c41734d7d8a3e03040fa4d7b840605426bac3cd0b1e411a6b7c4eb2205251e4a3855493eb07f4103820313e9358e57a8d51821e2ac269dc45f09de3a4a697c38520e118a63148554980f13ec2068c070a6207640ee84e10ee2203a675c0af08a6036c8354ce98f3236ca66dc5e90f12192266bc7a72579087610e80e699ab08441dd45259216))))) (q (q (q (ReplayFast.packedGroup 6 0x529463b4c7587f2323c438886718ca115c1f783df18e931961fc851518ca485c1f78c98991f0fe46474c7f993e115c63f4c8f991e115c64d8c76a94b485c1f78d5c88af145c2888456a947174c2aa445781ae115a806c55b191e00bc64d886f07a9360664c83f518c9101628b8511080a11546b9c87f10e135c61ef88691102145c288845499130f5c6444d1b854e4032644cc8919f532fe1ef8d42991334a468d8c890ae235c401884850a8a364465f8ca310fa1ecc1ef8d6108fe48446c04d718ae2155c1ea885b10fe328c2428d909947145c28894a29913346c69485450aae145c2888c89005e11fc1ea885910b61ecc432887f07be326c22a863f0ae2361c6b28d7309a2127c2374c899a52346c2a285170a2215c4652863f08aa21f43d983df091611fc6444c9b8a2e144ca524c89993632249088c98880f145c28984d11ae223d442c8865080e023c6514d1b8ad6346aa53c0d72935101628b85130b8a10121efc5170a2a0f7aa52c08f080d528e31f8454986f12a461b54a18cca0b52a24c50d2891527e3d083b8a93b0abc89f440b8b8a102aa4dc02700cd49a62be804310b249a44188e44a93300ec2bb8234a92f40fc2a091a684c7114c2288be2814f08e40538263102b205447854958d0a1a1c314549387461ab43c1487b8bf221ea2d2c5af0b4a15527d7cfaf04a9030e3138fcf01860b22a48c67105c5523e05589b2a91b19cc3378782a9171eac40840c381860a6aa44c2770245521e3d5902520f2189c3d5865b0b7a4b1a22dc45b290b220442e54838cd2199c3c1540d840e1e4ca0683aea90315d4348547f8e020d72a3ec6f109da1c72a3dc20706de0eb289ec0b9227951e628e851b0a3e2f7c22f8be0a8ef082c6bd501f821e054480f849a8c0f181c32b46a78d521a9c2aa514f863a453a2ffc7a30bfe1a9c34286e8a8eb0abc5a7547386be41e219ac335235951c63d4865aa29f01848dd914f21cd35ee095869b0f260ebc4278261111e23a46bd91cd09061b22a37c7a7265d51b62d4946ca33f1e548cf546d8b66411aa35c3e51755467e104919ea8d314d47f18002a8cf1d0c0dd406d84720bda035c46d09c50006036800100d5087605f821ca8cb174c20a54638b161e0aa30c7ad23d9517e77a8ef90e2a3beaa2ec117022a0e9488381f5030242029ccc0712731516e10383ac904718643248823057520ae28b839d0c3e20ac15d5459826e05b293ec20724f9495e2b692570c21515e1e783cb0aa2151c308841ea8ab19ac23747559e223ccc2438e5881bf1d5406f5453a6423c547a3848b1cb951462438f12a50b15042a4861096fb2df49428b8aa89f3cf478b84811cbd513678a8f3b09023972a25c6390e3951261c4860f0e99511e1c19068a86b50d414d54458ba21842a21c7710eca1952a20c5a70b62411a7d9cfb31e0550fe3b887650cb150f62d785a5208d50ee09b8346a87331bc68e54378f46196aa1ac097037d502e0cf81a31ca14fae5728b6506d62d6a59bc365166d307660e93ea962b13d42738b14965f13d42738b2ea06b139c81a4da18bb236829fac79127e94e6e100940a985b1e3c61653618dfe4d8217ac31b05e94d5e35b939a935f187c4d753458d6e4d5a235c58f268904f609e846a988f1c1c623511b8702446a260c5130981509601783c7878e0f52a0ecf350d823ce29b1c0352645204e4f0845f13cd1fa640987e8a1b342ac210404d809a50b2715c4831c5540aea12902b21b14c8e2b88230a6434c8473184851ca54c8624484871e352b7618f8adc9ad71e546b593628b1316241275139a27250828a2c795228a19226e0d323284136de8de84ba9b4316249904d9b9b8a3bdc12e8e9c967f370412d8db6967b368412d8d9a8fef043c3fb4b3b967a2cfc18a8b3a952b2cf454a8321167d3056095849895db2bb460a5139a2725072a19cb6116aa0c545b85323a2724c8a923c091248d50c624284791bdd233e02188cea233011c88c4e719cda39d423f8e70a85f0c7c18c8b8ea85b1624128542b9e9a122c7304f678ac640726dacdb5091612047b34db59ec2120c7ae4dada85636b46d7847f1b6950aea15848b090237baa15cde50906378aa14c63f1bad509e42c88650815509686c848309163c4a5bac45f021e3a2a46ac36311a92d5e5ab8b7495870c5456153d185824f4282dc8f50056416aa11c04500863aeaa01c04500863a8a9f1c6772805305660a8b16a7b73b0c1528f0a9f5b0a847d68eca951b2a349ed5231a4622a8a60acc1506ce2e7246ac17511a9302618d8c08954348c45508aa8a7730c6c9dc53dba7c64f6a93ec79324fa0eba668c77f0efa30460808470958b3344608832115893a06749847f1d01334e0bb84eb19a550863cb83aea83f38743608e20a6471e5c324502ba056396a6d5c203029d26b63ca89ac8c8b4c8c3224b9784162c363cc8daa95db2e5c586836115d950763cb8644a837103422253b38f2e19148b7d13922dd2e5e1b68363172d43a687493b32175506634d8496951b4f8c10181fd1519307660e836506e22c3260ecc1d06c62cd2a0bc20303fa2a42608ccd118214d6e2c3935a941328245305415810a09eaa09c1e303d602747e953ed8efe1df42ec829d27da024c0fa4fcd8cfe13cc7e654118a0e10a293ed27d0d955016023823ca2db0e243b887690a1a) (ReplayFast.packedGroup 6 0x2f0455d831317b14d7600e811ea5b719ac23a52a18d0a1a1c2aa529b8706429a944c7a1254149863a09480a4bf0ab49a5523184ea48128e8c3ed0a9210520e4c7a3039132ce2ea8cb29007153c40151c380620f527b5c5630aba3daa8cdc02f22ff15742be92b8a2d71e7432d4c3f8cd630fa8afca1b062a28625aacb61062a2d528a9c7670eee196a142c34b25120a12659ccb3052e024c16651198c4a4fa283dc50d085141661fa8baaa07b1e8c2dc8810a01b0c645de45ef826e17ba16ac66305a93eb61af8fad21453ffe35b938080ef01dc9294ff79e9a3fa671082a51d99219e384835c90070a2c8184461808a15ec1e480270ab2089404685c7116a200c43387b908c2485a7d4c4d903213dee2ba82308b5f16bc3534f6f89a211d27a8cf7b09163dba19ac6ad0669037e103836d0142037a738c33723e506ae0ba836b035531363d38c4c9cd3150c2a786909ccf0e840ef81e7073e0acc1c594670719368e33586909b230bb493d4d8fa872520a6c3c51d23a1361608e945298ef084463b4d8182861adc6d3830d047e0d1a6bdcfe9023e04840ad8da29ae3446c1ac87050d2127667df8fbd041a4604a1a49cf939e25ac18f89d89acb440c2498d61910a229a267c52922be133a6aec7ab07713556227919a9aa7139447d4d4f8e0241ea6a3c385293d350e2a0854b0d212ca63d38b288def133426586f7081134a630c8795233e114c96d4d238f2a467c22991c289a7134c2374d059b6a39c267dc67f16a1332e9f191bc84cf16641334cc388be473265fc0f5294101363bb804d061532961018d7a994716ec32b4c9f884251942144aa1954248c264dc5610aba158c7d44c998a92150c2e04c958a9a151c2e04c8f8d5a0c22644d1e3037131fe94d823a987b00b40ce80a898771e8c32c4aa1874e2a8261bc203040e28020d0d40b1bea068470742d58afa0bb412d859f117a20c4075823d00120b52610c03720b12f9e1579322963f089404687b095af088c88c452f8a5e23d2391c78b0e4523c64788e6908fe399a478c48b09023d4243ec189021120868cf903928411d86273923b22be242a3abc4ed12151d462778be68c5f076c821443f8ea61d4422f849b099a0f7e44c888c83a70e9431787828393439432d41bd8a2e06f421f851310fa145461b41bd90fa10fc1ef867b0ec2145c0e481d30eae145427d88fb095212d425b8c21187a2b5c1908c7f270e1b2458f810b11e2084c4108185037a215461d835f27e1320e27e8ff490fb144428b843f17c506360c6887c98ff043c9c34c778706472263ac4af0d1d101e20384ba98cb086c1db440787ca101a1d6d1530759101e2038448989f0f9c5ed4b29865e335221fc43f1652144c28a8c0717d5063e0c78c2b08e6313a628c18f189f1c2c1ac4c4d8676085c1dd4b29887e2ca222bc70b226510fe22b843f081a332a220c8c924e110fe2578777189a07ac22084a707be19ac21f8bdb03ca497c8bf86890ae6108a626c45707ca506a3f2c4f90fca282a233c3cf08cd30fe1e7856d29452ca628a851117d921f60c4802290d345ac1d54467881e15521efc5130a2221f41ef8bf488ab110c2228777080f07ac25343df88aa0f7c6948b29080e21a422184450ee2079427144079652115420384670885101e1ef8d2907e60fbc1fa8d531906158c24284071b1d119e594887d191214542888bed07a2119a61cc6ff09c52f6e22184450ee22f6a615c18f20792ca643e85110a2e2f8a56dc50109b5232e9ae8ff705e9119e233862890fb12d425485130a2a2fac25484551a52232c60385170a2a21f2465c79f09fa4fec9b047078e061c1c2aa487f8c4a203a22ac5170a2a144443f840d165230e422a84b51879115622a83df1196363c43f840d0a2a2ca428b8511187223ec6108c2b1a51232e43f840d0a2a2ca428b84550a2230e447d8c2107be34a461f8c3d096e0fdc56b8adb119530fe28a85110a2e12d461c4c2b8a2a144428b8c390cfe122461f821915ae232e19088ca965321fc20685170a2212a45f14adb891612246a7487f88aa115c43f48cb8ec207240e9875724c10306060844890ff14542898511189a23ec61583df1a5221fc62785130a221454626876103a61d5c33f8c510432142c56d8b29021e0c847ff86cc90ff144c2888515096a313222acd290a261454288845510fe31342838c510cfe12d4627487f8a2e145428884fb081a30e243ecc3d0cfe30fa434c3ef07e6354c23f8d8488ab115422bc5130a2212a45fa44558a2e144427d840d17c5101600893be87bf0f7c694845718ca33ea1efc3ef1a52115c632863f0a2e14441ef88691a850f7e22b863f080a34a428b851108aa21f443f87b311960f7c6b08c718e2a14d4440c29f29311016694845718ca18fc2028c7108ae18fc6b8486987be22044344c719a86105c6ae488191021152632c55b194621f443f87b310b60f7c63b906688af34a42ad8c6508ae3554242848b08fe36446618d8718e2127c6b283df0f6621641ea802f194931c607e847109a2108a22bcc6518ea31c422b4c7791ea00bc6c04c719a5240346824457992a351c64d887110ce21fc22b8c7107ea32fa63acc651a52106c67d855b090a327c01783d510b2216c3d9887f07be31fc1fa8d6098cb348c20c8c7510fa1ecc4328c771936319263bc3f90a2a)) (q (ReplayFast.packedGroup 6 0x53c64db94b329c1537e8cf88a504121a7445b86170c32537c06183151041537e1e683cf07a211544c454098c2e187c4c84feb879a0f4434d869d29bd3e1e7f5929c9cf710b473d4e8987960f447c3848b1f3d39f6748847f1cf939ee1e583cd1d0e11fc73d4e85879a0f3c1e88e891d1610b47424cab99565022a77d4c9133153b62a980210aa20dec87490b9065a0b92a75c30f293d261e1cc839d130d53a63d0932ea7bb0c3ca6493dca9c70f341e8869b29c5348e1048d22a9cf0f3c1e886f30de2265c615899ea9570f341e8869b0d3a52aaa72c5530a8e15442a683cd07a21a6c34e8947237a2502a68c32300dd51ee00f855128f6030c14c899906be154c010897706d20dcc4cb895103063f2c1aa876505ca0cb466a547b86de25da81cc78b28f640e49dd51ff879e0f4445b91ff0de2261c615898c93bb0f341e8869b0d3a534228ac5150a262772a66d19113e525261e783d1129143de1b590f6936f0f341e889b7237a27428a8c3cd07a25332814c1d1015a086c81483b700b645426aacc2b139933361e683d1025604a46aa46c98f220f341e886c9199a538e34e8d54a9c30f341e88985237a262a920c61f2481537e4ee91bd1375501ea0388a685af199416b54dd8f2e192aa6cc6170c322754a59898ea9af27848f2892ca9a718644eb54bf8de21e3438f54ad83d21e0aa55c995237a2672417c6ad060d20661768cbf105e20246f842d781ea0d2c16b8819211121be21692bb10de4a92a43c18306a950d61cd8397064950163d39068a45750d4915538b92464c96480899aa397008400a8120a36b1e9c1dc50d384de094a854c56111e941f630b899aa0d71584152904d8bda402447a4fc5a64a01a2747c383189937c62bf940499b71dbc3a340df84121e6466d852b11561f6406f4de98f3a18148124d55938246f44f140df99b61e6410483cd079616f41fe805b0d160f3c8d980df1aaa1814286841e9aab41f44ed40df87960f3c211860512be037c4c04cdb87960f3c227868b13b618142114c7787360e744c24c39a3f625825d1cadb003e0f2c2868c9e920f37a480e8f8692030f341e793e4908b0f3c1e88c3883ab0da40ea48438412114c8a2472189ee07fc3c590a922911a2e1e683cf2955030e0619027133113aea5f84eb12bd0ade04183fc818752cc4cc94c109ca248c15b8721018625444cd89ab0c2e1144345896710862374422946123da26943d392dd0b3201ba422c9ab1336185c4bb8cdb0a1a26ca421c4e5206e41ac28489a48d17248c4d5821109ca154c2a385511ea6472c4d9868b00de1a7442189770c2217a4a478f4c90871e24a59899b0c2e145c21d9461132e26948ff88a520d5030e17589510f56189c2a8821118ee3f1494f80c3236a434a390c2b713321c844a88843132a0cb449f4843a5365352168c2e705a11c863908f5312a11fbe10891ca8e43151c00a8235124652cc2a98021079a0f4421d82e7132a46f446d94a312a226cc4cd899d12ce01bca30812b00c20c8c4d2844f27150ade4cc94c11246534ca43843b056e1c844ca855300420b9ca5983cd07a246f446d94a3295a07ec4cd8997133a259c037851701620e640ba812b064637c2390c2b7290e10ec49194b31366265c094839b03f605d41b5899b0a2e02c43de87ef14150ade49194b3056e0d3e058899a856f521c21d892309ca0adc49f855300420b9c4ca82d1842e0cb409b8ba306110adea5982d108760adc0ba899685a3144428a851713aa251425689d0856f10ec0fd94b3108a22c449f8cd7056e04c4a6c94d7133635544d242b787361ef40eb87ef1086265c4d98901073652cc15b83c10de60dac0d5834f069a0b444cd806f0f0e1a74390904d120e186c40e484587360bac21d81fb0aa6006c2a385510a9a0f341e888450ffe04940988e8f04a65364a6d8943128e0d3c253827d0eee0b22a6dc4b1133953664a784b113c5535e09884ad13393a3e49f83cd07a23a3c3b384a71339521e4bb89232966535ca4389a5133602842278e16929325246158942a9af248c2a385510c2202844d58e1f0bd226caa69d4d329ab151c00a8234a9a70f2c1e7860f084553464de91bd13bd533e1c29078a99b24948de892c93e31e4429149eda99a27b43ca89f0a99b1e3c3c889eaa99708244d654c984220e1c85c54c78aa6151c34844eb89d627baa62c44f08a6275a275c4eb13d1530e30b89aca75f1e841bd93af217553061e583cf084152fea5f84f109ee2792a5fc95b09d22562a5ec4f909e6256aa5dc7b129731f0403454b7850e0ad2390c36b0e412b6e1e783d10dfe2b6aa5ac5031d6952ce31883cd079e032c22554b18b720ff2a57c923295b01844b354ab8c4a110a75ac1851d691d3e065874ea9534bcc83681031fe9529619783b8a9470cbc356830903b641129d1c6f122921e1c33f889727455286339846ea90b3f2441c5467841a4602a1ac371243548ae915921aa8370d947e6540b8e6e1cac3c153fb8836203a158c2b107294fcea428458a7e30df475853bf83164fca9c3c3650e41173e2e785d10f050b6616c8344a6f715b46d14c1f88a6283a5d3c60d0bfa15525d1c76720852dbe84e85550baa0b2a59bd37b15752c66268850e961f2c6459b8b0f06e2307a59bc363166d28b65168ba3174d2dae5b5844f16dd4e063a08428a6c3) (ReplayFast.packedGroup 6 0x154c2a3868907a210bc7ca8d8b0326140c28484e5122e0f2c1e78e971c72108c047802f0bc610c40a281651bde035c02292e0885f140c28484bf122e154c2a3868900de1204217898108be2512217c50909ca0f2c1e683cf085a359c74381b708463dcc2f1842f13d22794227844d125e279c8f2860913320dbc4bd442f885e06f4262845f1292538c4f789e30f22448c96e4949837a0f341e8878728fa23fc47b9037116e1a744ee844f089a43fc8a8899923ca535c8de89be897f12fca608503291e154c2a3868907960f447c784bf29820f3c1e68f811302117c0378509128b25243458944929301bc4a4894593b626dc4e889d5060a12c44a24949879a0f3c1e8890108aa24b44a489de93030f341e783d113a61424480868b08aa2794497894988a6204a25fc9170aa6151c344806f07960f341e783d1129226044e084bf0cfe257c9e184ef1f163df422f842d13c611544ed44bf87960f447c88f8f097e256427c93c29383154c2a38689027201bc1e589cd138e19fc2768f909303154c2a38689027201bc1e583cd079e0f446158bdb139a270c33f8f809293154c2a38689027201bc01083cb002a0f3c1e889491f1e19fc4e6895f1856143c25b811b129e043c73f49498aa6151c344813907960f341e783d113023e044a4850f1856270c4e4895792021a2c4938453139525261e585530a8e1a244c083cf079a3e0409c806f0042005427d89b512ae117c4ac84b7023627044a449578796154c01085470aa2153400a8957096e046c4a389c1821e3a0a4dac3cd079e0f4424a8455095a26dc4ed8955276225124c0c9170aa6151c344813900de008400a83cd079e0f4433f8483139a30ac4f4850f08be278c22a84ad13b6046c73d49178aa6151c34483cf291e3cba218c1bd00de0f341e783d1097646f422a89170f0e26044ee89e5086227524c0c06f0f0e26044a089bb040a51f48968526930301bc3c381bd02721a741828945129210c6218913528f90c1634e8304922f27bc4a789c10f2208149dc485787960f3c1e88f8308fe3e5a30dc4b7023514961e583d11e8e3cec23f8f148a230f341e889c5237a26d2267c76f0e91118e9c3912d21fd04e609c83ab1ade254209ccd6f12a204e4a60430586364ea209cc4e50a06118c267806f060a1e1c3798399079a0f4433f89a50a22172406189990422186c34a869d1fd6129c4c2817d024a04e4a7282051b66440c1af88a9114a472413087bd137e02bc81485248c371724061850309ca215c30d898d0c3e18644e9868b13cd215e288867f0f0e1bcc1cc83cb079e22dc47b871d0bc6108a30dc5c901860f341e783d10c3611543abd40929a62622364d07d1355186e0be85c91332084427286f30d16186c1af91c88c371eac33f87871f9a1c7c10488fd11fe23a481b8849273a148c8d4830f085e4cbc49545c98de6082ca0d4463899e0c14037846313be27744f289bd0c920f7c3ab44cf879a0f448de851500de0c143c386f30aa6151c267868907320f3c33f85c913be27744f2875708be21247cd8f95117610d4a6c89d50d1627aa2e4c3cd07a246f4231c99d00de40d44cf43059ade133c03783cd07a2257c18291bd13c60eac4f79035296a27a2182c4cf1ade257c18289ef07571424a6043058756133c4e08d6f12be4aa403794e3073214443c8885713d205f4273903513c64b744528897116e0c14266846313b652cca6f446388c61724273903513c64b7445488e9122e0f041e583cd0c3e185c30d8435132627cc0618361062a260436486090d0211fc80a8f7e8757133c6b7895f296a0eaa42bc4cf1ade52d44af43ab899e27046b7895f00de215c4f789e907561e3ca6643ab8756264c92085132552538c1cc88bb077a192425489e28757538ca5980c313b60c54a78884b0756080c25b894ea9e3144c9548399116e185ca664857899e27a428989c11ade257c954806f29c60e643c884e7206a278c96e88a5116222dca6f885501860c5442b54dfa482264a96ec527040a12c44a752a9879e0f4437586f9255227a2920c61f0c32276c34589f2a397145c9204d6f8aa6151c267868907960f4481581932395133e56d84ce93db260c4ca823912cd240e34d89031215275e1e583cf0c1e109a4c5c321040650823fbc79306421fda267c4cf122b0f2c1e785070841133e26788d98c0a1afe1e583cf0845133e03789ed099e27ac4f3903513c21afc1e683cf07a211544eb861f132212c45d180c3129a3adc4ae46bf879a0f4481a89e1237a26fc34e8399079e35bc4ae84551745133e4cf84cf1349192622f937e899f27b403784cf0a4a240432486170c32262481a84e7018626dc18a8a648c9327b426785250c92113437c8513073201bc2738523114a52ac45b42b787960f3415b464992020e640379035136e1a746b78ba312a9149637c8513073201bc1e683cf07a240d4273892d22a21a7429288b7114a27c422684551255149630b8619125652cc48e44cf82fa1be41cc820908a61494037919f114a225c22982090a261c3c27384cf099a118ca6f89150c921a7445b86170c322744a59898a8c93467c45588d9114a114c10483c129e622dc32492dd0d3217142cb86bf202a208469180c329c1537e8cf88b1114a08241e683d129be53cc45b8695094e04943ff80af016253c2a79c6170c32))) (q (q (ReplayFast.packedGroup 6 0xc6c6618510842b007c09c812902561442097c06f003e04bc1908214825f04bc10ac06f08021e4400f814507560f2c1e683d121ba22a447487e7077e049402d84bb094e1a545d286cc825f02b44cc837b29d5007e1d580ad0aa6151c2a883cb0a9a0f3400f8901174604bc1c0894b12b6020410a81fd07fa164c1ee85bd13d6536435f85e30c1e25f41b693b287bb007c1e683cb07560e044a5808107fa02b446c8c94870324fc25883811339085610a80c3133234bca76438180de02b456d801f12022e8c3c883dd0702267a1eed0dd12a10e0622f806f0d3602b400f890117460f341e5808107fa164c01080151152223c474849b0d9a0494187812121d504be00f80ad12022e8c0678adb075604e403783cb079a0f444e48953138e250c21789c30f2243742588081115222944e283fd111e225c34d8593092e400487083dd085a1a04483401f8272265c1d589a5015a04bc28689d7003e154488e8299018611541c093dd14c90e0668b8551015a44741c089d888ab02b456d84e7133d04be0568adb075604bc22a84e709ea256222ac95b09de2792097c06f025e10043c8852721ba082448d41c7842e0cb425f412f88aa04bc22f81c6897f1e841bd83ba88ab536c49f442f815a2b6c09c89c71286117c25889c4825f04bc49f440386f6527a097d4db025e10061d589a4825f04bc0e3c0ad15b6267a097c4011152223c037869b0936072c4528897099610bc24586810f2204bc0e38125092a229c82488e907560f2c1e684bb08aa1b342c9840302ca0ff222ac06f0d820eac1e884bb08aa0fec0b28e9488ab0c3c010801502421152248c02b1f8911561e683cf07a23a2c7428daf02da40740ee80d7088a069c4aa442f8cf601bc3c8888f0d36126c0928497092a23a444383ab015a1c3c1e583cd079e0f4424784bb02163a2421684030d9a3e3418783fb02da077410b8445133224aca6280df139d100e33d83cb079a0f442c986c107fa05ac682440180de1a6c45488e90f22223c24b86c50af6229444b849b0396133437a84cb0b96221c1e08491091a00c42ae83d510b2244445943ab922a02b605684a9075502b64d28403079a0f4420091bd00de02b44d984f313e2229c470948f0f22148409c899729ce12ec38f871d06be51ec2f194b6880701bc05689b309e627c44528791085e145c201839708aa539c4c1861f116d100e03780ad136613cc4f888a911d2100ca55939c880701bc05689b309e627c445488e9291e1e442a985470d1211543628403220a259c12d8ebc88071484200845513320f341e891bd04ae100c8fd84ba88ab52ac0374403879a0f4420091bd05d6148420192b30649100e0378791015a26cc27989f1115223a4a4786c5085e10ac3ab840105d6229443b9051206e145c2a985470d120f3c1e8883b107a20c44328403185611548ff88bb0172473c4d786f1247237c415e445587a20e746c5898d08be5382201c13900de0f044898987139622ec2cb85950dde1bb445a44018272265c03780ad136613cc4f888a911d240dc3c8842f0a2e10041cd869d060a4e7418a83190186266420194e71175100e30f9409187224e2200c3d1079e30ac03780ad136613cc4f888a711c2523c3c889bb0de251f438f85e306be1004061836f296e25e2200c5530a8e1a24a47806f0f2226cc05684f313e2229c470947d0de2229443b88a9110e40dc458842f0a2e006c1e0854d079a0f4463b8255130a187c05c91cf135e22ec20184010d2a1a6c34b8699137212c42538941024a08143ff84c702f212342488ebf0ac200c456b443188be126c0e5913a885f10bc05685530a8e1a2409c806f07960f3c1e884311f123e7c23c84bf0f0e11544e189d5185627c44e988a711c2108c2f1947c88ab02b41e583cd079e0f443458445088611540f286130ee2138c40984230bc635ac4d244bf879a0f3c1e889cd13b630ac22a89e908be278a218c42f015a04e403783cd079e0f4433f868110ae27344ed89ef185652cc480868b088627a44c9893513e6184c2738d2319d608247ed9144885f01bc1e683cf07a20eac22a89b52322084c2848944875712dc056813900de008400a83cf07a210bc33f89cd13c6253c61583ab13d2046c5ba895e885f02b42a985470d1200841e5801507a23e247cf848108f239f47d08509023502b62a985470d1201bc48b84bf085e13ac05684310a4a13ec30d842d136a267c22f899c8c3712040108015079a186c7434525897e10c424080ad09d610bc48b85530a8e1a2409c806f00420f2c00a83cd079e0f442878c2b12a627244ab89c3085a3a1c08d816509620ff44e285930d364382218c0ad0aa6151c3448430815b10bc037867f12be0f441e78139139a30ac4f4817709d6143c25f848b08fe008400a80ad0c363a12056c95f037a0f341e789b513b6278ca5993e5088a264c49a80ad073a07ec25b894f199a390a275d48f085e12fc2a985470d12252427583d10a4a3e92275c139079e0f4427594bd1aa9149625f85530a8e1a2423c85249293154c2a3868900420f2c00a83d1129225ec23c861b162125ee010801507a23e94243861b1d2d2526010801507a2121423f848b0c363a4a4a2c139128a270a217c42f298125168569456885f523c2a985470d1210bc08584c587a20f2c815443187a23d02217c4bf079a) (ReplayFast.packedGroup 6 0x26920a8c01b015a007c3ca936710a2049409589b9065e04ba05fc01b1232114c4a540b193a22404496406d803e0cec37090c9041d006e4d5840300da05bc0a8801b017e153412980ad05ee0efc0aa80c313320a1c1c08925016224b448e8919026208e43f54381803e1e8c01083cb002a0f4499784550dc20e02143c3dd003e24c44de8455003e1e8c01083cb002a0f4499784b5131e1b8411c811f1c9105561df801b0a9a094c00f83cd050e336487e80b1096a0ea44de898f047205521d4c0ad0416439c427826102be10bc4dc83a9128110be05685530a8e15442a6842f128e4ef449c442f815a477a143c01f0b720f2c1e680b1050d0556056801f079a0f444ea913d104a09840af91e113be12cc35584a712960494101815485ef02fc4df816f02a202b400f83bf016212d44f0894d13d61a9409891bb0fc6098441a884f085e0bda036c0cf00da02c4864442f8472264445180c280db10bc21c801f097212d41df816f02a202b44f089eb129a1a94098914f2376030c3f18991106a01b221cc01f017e0f2c1e694b1137d05be00f84b9003602fc2a6825302a225cc4b4816f219210e20b7c39b015a007c1e68cd921fa25ac4b0851701720efc05884b512da24dc4b8812b0d4a46ec10287e304c2222c3de88a90c9205bc9b7896f108a25d20a8c01f0972054225fc0ad01bd11563d1833b265d054602d843908aa10bc4a6801f096a27ac10283bf017e4cec48080ad00420f2c00a83cd07a20ff436e86e71b6a34140a8811b04c22e8c454936f13e5115622a894d00c224ca22ac05b085d10e600f83cb079a52c44b940bf803e02fc37080b1002a008408f84c4841f00841e5801507a2047c6d640df8f3232aa05fc3cd07a246f422a89e101622534095843912e6037c056801f096a27ac3cc914f0fce24cc4ae820f01ce007c0f580bf220a04ba22ac4390162007c1e683cb08aa4324a584455803e10e481e9105266a04ba21cc9ab080746cca6a40df803e1ab400a89990806115406f897f214a10e206fc01f0f4e0ee41bb80de88ab007c4cc87a701861152201c01f13321e9c061840308ab4414317812e8807100c2df801e8807266400f829f0f4e1ab400a90a50dd10ade3528648850f43241fe40ad815a02c625c801e815b24fc00f84b5016202b4187801f0aa600842a682e7050e1ab415b80c31332476409f42b7861e154c056802105ce007c1438c8f03d6100c0588203134a265c15b842f13550ade1e683cf056e11349f2899a856f2c341b1931f12a10a1e058801f050e476415b44398f4616ec374442f803e0f2c1e694b0880702c4187801f28de266418e808312cd10064198cbe877f12bc00f42b7856e2662143c967062e2652058c145061e007c010801b0796153400a83d129aa02c414382b70186266412a929b1a8e046ca6383ab13da39221d5c5bf04f50a1e00f80ad028a0c3c01083cb002a0f4406f8999063a0a1c36d8381823e40aa143c0df1332007c25a84af003e1ab42a983d112ce26944cb899d0b7e3adc3b086e912a2267c282948081bf007c2a9802105ce528a058c14529aa0c3c01083cb002a0f4405889991a8e047ca63902a816302b41d594d5003e0c3c2a98021079a0f3c189899501be08dc058844503d60b9c64740df803e154c01083808163007c25a84af0162249c48e892d126224ac723913d0ec2246c414892f1d6a40dc27290fe81630514864805b003e12d4058898f13aa187c1438451236627aa058c2030f3202c406f89890eae531414340b18162113c89293ba8757051486480ad061e030c1898995003e154c010823f07030b9c41742b78626265206fc68b01be270c1b28f58850f227c8c1890481bb1dc43a440ad815a0c4c4ca80ad063a03744b38923042b0adc00f40dd842a02b418e8203061e0a1c1d5842b003e1ab44b38f2913561b243cb8451070223743258593077e016c06e84b50fb2269445593ba877f499c00f4381803e40dc8cf838087570a1c10a80ad003e260c1d5879907010eae1e883cf18560f348de8515133a04ac4cf83bf02ee05e40bd89510756471c414903727760f061ee89a487570d2400f827d223a0f0445583aa878326cc30f891107821f641ee89a5087240e42279089113e206c02e805f0f710f7625a801e877f080c1cb801f0f7a22941d5d3bb070312d44d24287842a02b418782871306266c1e683d1237a267409583cf1856145400f838103d604bc11b83d1079e30ac4cf8203072e0f341d58829206e075c0bb895108861a2c3b489ab233e44bc4d243ab879a0f3c15d861308850e061e783cd08890d3e085939e850f52cc4cd4215842a52cc1a780ad06260c7400f828712d2249415bc5bf056d0a1e056831d042a0c3c2a3801512ce2d3c1438234842b08540578982842b248c4c180b9264904be356830a815b0c3c4cc801f0f4e04bc05641398f16440a097c37919a902b618780ad13320f441e78c2b079a04bc8de89b312a2267c4ce81f902ee452439088a1134a1fe483f835f141504be2a9830f015a151c3488021028a005408d80c300360f2c2a683d105ca0954724899505da2544478810f1cc902b62018998803f04bc4a88139015a446c00f81450756154c01083cd07a236dc17241398272265a097c06f08021e4400f80ad027204bc86e8adb1152271c44782150fce)) (q (ReplayFast.packedGroup 6 0x146c3738341061a4b346588cfd12a71204689495183e615ac119800f02461df43b587db05960abc373865921b5253e13b9086929b0f0c1e28d44929719b4a4049018b7e048a3b9c27b210d0b962b5803723a6240205fc7811a2e15d43bc81ef06161df43b981e90cda520417282e30e82004c1ad823504660a3c419827b07ea02fa4a4c5670b7e43524a2cd3f128a33124a3c56b04de41824a2c14d190d250e1768cbe9283161486941198066046249fc8e318d124e62a491a6926f035c297493192622e0a499c5190a3e2d8a498cb8509d22e2a497cd4925f2338a491c5ad0aa91e0649183f70f0211f405b492392624d3a3c0c77312721dac27289310e9624bc9688923126e35342438cbd0f02047469c816518fa24cc68e94390a4b14949294937928224bc49192d107f231f46bc8c9d03e614640f0851b033e035c0718a1109ce283a498c923127e24bc96889371262353420c8d6d1af210b41f78d5e926324e4497873f25a224dc6a0860f0ada248c3b9876b03c207a42438cbd0f020eec4a1835921aa24c464e49438a32146c57684e709ea2c545758361161524de23e893712830fdc05b493788fa11e449c860f125e471465a492f927213943b9876b0a3a146c28f8745126e519420c801d08e224bc6c684791ab524be23d892e9273248c28c851b015a24e427384ed166924e628d8519015a2cc42798b2c926f248c49b8939128224fe49f84ef128524e66bb847b1271250e28c851b0a3e2c8427a8c40928310b44a0847b08f235a41f78d5a927335b496a893892832504242893925aa357c1f78d4c928336349838d68927f146428d851f1646139c5904937926e35e496a8d7f12731224658493788f635fa491c4e503c207a449181ba926b07bc0f086dd218a0fec0b6492580e6008a491c925053e248a499d2d509ca0fdc6a684851b1a1cfc214492f890a3532495c4ed17e9249649789250a3224ac1c48b84925724ac276892f0a323002495c92f125524c636e8004925f249428d84f309ce2fec1c48b82925b1b7c346492b8a32146c5fa492789e629da492c4e503c207a40df4923a38215ac634491d80860114664491b8cc2198c6a692ed1a5924663ce9176922f4afc5438365151110c647f884911fa223c21849158d4a4dfa489c5f70c021552488c5fb0c161a9a483c39f0f565232480d0d501f63f0c19a811e91e3485c12f8f8691db40b461548d9a8760c32455c6ff2691228e7ff83428f4b1e94897489f83b24552236c70308da41ca43dc5650c21015602a8d9690ef026c2ef829890df083486881b890d7032401148578e8219ac9ac90ba90a3114450f48458c7e3c0a41ed26b07c120ee3bb87690dd1168e01c920e8b4321ac6f845338b4614cc2d04587855a5262143c58728c5072614382b6802b00540e44835802a2dba419c015254120a600a8ba6904300547db45af802a16ba401c01510051c1e00a8706831b00540c6481b802a3222409c01523c51fe600a946c8fd70054a1e45ff802a17fa353c0150d4d1f8e00a945c8f7f005482047bd802a52523b0c01528811d5e00a887a8e430054a0946f5802a305a314c0150c511bbe00a90708b0300542c040bd802a02f2364c01521011afe00a909c8d57005462146a9802a479a345c015176d1a2600a910a8d030054872464b802a40c2324c01520c5070e00a81c28c8f0054823462f802a3fc230dc0151fa9172e00a8fd2828300540a04023802a008a2aac0150aa908e63d182388b4b0f0c95d802f22b90f761ee84228b2f137c64f45958ee2196a2a9c1e72959118e3c68462897f07fc25f45518c3253722a6c56110dd151e1d3922a8a53331c6c7452584b249a2063c0c72731145e3d394a489a719cc26945158dfe4e3a288c20b186d13ae1039420831309b4a4b406b831201aa0dec1bd1a19131e00a9106898b0e6c88844bf8f1645ea22ac1f914150b7635882dc88731814a08442f81924fe2201ca4517c90f76214850308290f4678284791df90f3e3cf91b881b7036c29443cd867246d21e5c21123b50f0627d88fa842f085c85c43bf8ed2077482143a99dba0d2c7634381a8fe0e2a19dc64711d90bde2848fbc850f0f7c485415380c2054a11cc5b921d9085637f8748841f0cec34641a18ac600ac17687bf1be105be55d85e9157d055636986db0f05054629b8cb88187157402392210b3a1134457901907a902fe35485908163005438287090b4902b627784f909ea3162036c1a121f100863129436803f0dac5ee401b83fe07f40fd8a5a802b0f0400a8999015a0f2c1e78a6509ca108200ac01f096a269400f84b9127e005412b801b0f2a007c3d383bf016202b44ce897702561f9c4a8944704220e0ca57806d07750056058801f097202b42a980210a8e0f2c00a83d112ce047c4bb83391a0a351c34840b1817e259c058815500c2030c1df801b07821e540aa8145015a154c0108547079600541e8899d023e4e2c09587e71a0a11344a88691097e53ba061c01f0162016c1e583cd0dce0ff2058c0bf0162030c882899902aa0f0400d83bf02a21134229938a816305541e08205003602b425f90e71042113442783bf20ae02c20aac01f097224fa05fc215124602fc061801b0782348c4c140bf842a007c25a84b902aa02fc25f894a82ab007c25a82150406006c05689231042) (q (ReplayFast.packedGroup 6 0x4c4a4bbc0430afa3f824bac79d0d1925ce3e4800092e3204c0f44499a7064eda24bc7150e363c320e5c8a9114a223c44b849709321d640e584cc92df15cc6d1496d93f6043c503496b8e0e256a4b4c31500dd259e0ef81f101cd136e38384da92c31d9c3bb865892bf309c1898c0c92bb494458f87cc92b7176c20a44e18e0e1382058c3a1016207ba4acc0e7256a042405e49578316254e0c3802292a32d2c9e08b42929b07748ba4945a4ea0d5a275c06104020c748a584ea83c313e40f0494380a6013c0f44937805624da49ac25f14d124ce01a8f7a925f49543358c74925324a44978e97090a39fa497c47908f63a0a494ce811d312476380837b0e91032e06591089237025c0f449078d5a4dda365c59906461b2a160c2c127c1231e5eb837b179120b65a1806f062a2d1a002c005120d015600280548fc7001455e4287800a0a1a0aac00502a91ee600294908b9f00142e74783800a519a3c0c00528151df60028d7a8cbb001432e4779800a4aaa0e9c00503a51dae0028c108dfb00146c146c3800a1f8a345c005291919c600294828cdf00147d74649800a524a317c00524911706002920a8b1b0014338451f800a4602080c00502011476002868a8a3700145804519800a2f0a162c005058911de00286fc888300142c64409800a19220fac005200507ce002862e83df00143c141e9800a07d20f0c787272502de2a5866f061a4fbc8d340b38a6e1022002c00503de02da002c0b307f6078400280310f02345c68e8bf910ba23340f483ff25f2106c0f9825b091600142ae8d0f0166110423b82f31b3248c469e44778166324c9188ca8888302cc653923119c10bce31f900e83e711dc68e41e983d2256c00241e9800a00c468e8bf910c61f540f082570166341c9b18c91053e0acc0478c3d19ed0786002803103c207bc5fc8d1c83c307bc17981e910b61edc42c80eb000a3474656855d0b3a343c68e863f0d7602cc3c08d1703c209d41368d251a5633cc494873d25a24214689894319dd078628f85191a1e07cc0f0844116d2039c42844418a3e343c05981f30a3a114c2268b67143a02048c68a9916be0c84a3b42f390b61edc00281ef1a3a32b485041e983de216c3db81e91a0200146878d1d195a428490186c110b2219469280b3006a343c3c08d170836341c679842d04ea491c5f38cde83d30fd4059400583d20012172c45316d1001605983fb1a3a0b946a580051ab6156c65680b307ea35144a6891b0f02345c2168d4925f2106c6718d57192e0a9431f833d08810b9668e80051ab602cc02d87810a32147428f8be317be0b943608d3502d62acc102812b0c2a149a172c00501661dac28e87790a3601bc37494791a9a11bc2a29310817f15fc459400583d2325c0f482e503de001401680be85cb023c046892e817f4b440f48d4d01e202cc1fa8d4503de50e4023882d1a6a347412d8223046e0f243dc880d1be20bb42ba8d2d0cda02fc34741ef87f602ca0f4c3f9016503a636e868c81c7035c80e40e18a8a1702059c0e103de1dac0f08779016631a401b89470ad608cc185904301c603a40f985190a3e12e42de8ddf03d1038e0598c690ad600dc11985190a3a16fc25d40b38166038407189450a3a146c179856b03c207bc0b690c50b7e08cc009847107ee34146d682e5029a11fc65a40e38a3a146c179856b03c207bc070816d218a16fc119801308e20fdc05980e305c90bce05980e114cd0b966c68cbd09163532059c0b301d3038467940b38166347407087811a2e07cc0f7876b0a3207843bc851f126a1b7465b82e5200e0eec18485bd01d207a69ff8d0f04c624ca071c51d0a362adc22f8ab4816703842c980b718d207a43c08d1725a21df40f9876b03c225440598d391a6a10746498d3701c6194c5388d3c816707840f780e10b2631a40b680b712a24b440f9814d01663274071920d1af102ce637825d0b2602dc0a6891d005201a43e088310d5e0bb43e387df046e1e0468b85190a3a146c07881130166064c2ac850f0e7a34c405f84ba816703c41e4814d18de097448e8029044632b43c08d170ed614640f0851b00d21f043e387cb10621ec43ef883f118e1abc53a80b3022650d42cf82f3062a064c0b986c30a1e40143a083bb15a125460708593016e31a40f487811a2e07cc0f08c73083a4b8c0718c7b12a232120f4cc6f25a207a42408c7c83d300c40f081ef02da32b428c851d123a097425d86bb214223143e48069029a120469c40e183d209dc05b80e112a6122c6954953a5a2254a070ccfd03d209dc68e89571a4a1dac3be865503e607840708d0f12a318fc49941e983d2421c67e41e992a202dc0f4848118fa4b442458c8683d3254468e891d016e00c41e1851d0a36147c0f492f912ba257c20a801d24a611c442c8d1312b232424afc543046525761e9851d0a36147c007801123a20ff20f4c1e912b70f4c211495981e22c7c66f493f8cc20cf20f4c93f258e1e0468b81e103d206e42b8851b0a32143c307822e92af1e0420e8d1692ab152c34749518ad608cc0098123127e25444aa92c70dce1df43b589570cb2152c2e049578f02345c28c851b12ae25641c2850e92b31e0468b81ef0a321de428d8341278a0dfc287495783de07843bc838327e24f141a049558ed607847e8893f12a2421c0f7851d0ef2) (ReplayFast.packedGroup 6 0xd4867885910ba021c74e87b3119a00f47fc83e105e612542158ec10bbe10a452884ba95bf1c6c0d194688fe3096c3f84ad39df23bc431f8ef6951f2a3c56f8ad2817b02f48c64cc58892330e3bb87710cf218a24e3c423138e10a265eca51085103862a580e096d73bec727848b1dd52cce599825b289d2cce7208ea109023aa2592ceeb1c9e12047794a2183be06e2509c5450c2121465928a13089e2cca172ca2116d6288442882e4997318a42244cb79c2200b47294cb5a66a0c2a658cf111e72122c72c4cad88e640aa655c9b90f7d32a600990c6994f11ac63ac58f0805146e63a81b10a352436486913726c532760ed81b881631e8c05842f38ab20bca64bc137278910c627684308d8708343614c7d83f231f25cbcb97276902de33b80b69007150c4014b61806e2d825accb5919e132560ff909693270abc4c9491d8f422472649c79121b91c0e9628e66818f04d4063406b8e0601aa14dc3510a8a0ab42a193d70535324603f80750045110611b844098ff088c63f47e583f21f92297c02b0a5d029e18c80a699130e748e546438f1e190a643c5c720d532160c18d7098fb04ac80f4c7b89de4e8a63bc25d268131d608c80f90a3531ce1918a5e952b0044879449989322a5216fc023030f061c16f454d9c1a3bc47758eed1df215347774c6f8f56444a26cc4d9084531063368c4098cf4fd43c58c34958b186c1844a9b958a2a6a5b0cc6726292d7601b8fb493b311f44ec8f8e95cb0c845724ad1863e0c7456c4ac595a20c741918c2e95372d845b883211535269656289a496b72f5c55c8313177d0b7e16f835a8207040c0f44b59998e096463643b5876a03925a9d2af1fc6404258dc0f512b90ed61fd83b496231e8c3744b0596360c6458244bf98de2d645719433097e2d6c5a9831516b921a65eb8ab918022f2410183650f1a21a216fc28f05be0d6200fc01f178d178634085e093af2c444eb90f5125131be2a393ea876b18741da4623a71201ba2ffc6570c4617fa634c5b90cad31668f4827a93a327440f74be597162f945bf4c4386d612fa620c66b021130e63138588986f250c1284c1b8b6215522a9c1850aa5305e1ca8ee8982307f41d74b9586d62e52606c6712329302e23583fc97f30c7c0374b9b86c62e6a5f2c37115d11c363b8874a88eb4f8c05b84748aa7079c2a981830e192e7e828913c8ea704ac10287e7021e1d4c8104b939726378412c8eb29727097c12d8dba9553122c2418f6c87030e041ca4aa3a85e2e7c1888b92893312645cf831d1551126618f8323154511066638440876b0ed424c4bc38ab625da5dbcec31e063a7c77f80911e011aa61ac82910d512e9e8c884ba974b078c04e861a97472bd41b78b0286cf0d9c57a4b9786c20db4579482b817220aa236c41b08da51925c1c55d2442166a46ac7a322a600542b686e88f271e4c46a4b77864232925b6cb6d00dd2dd685b84e296db0c8c18f8ab096bf3b047788e9d1dde02447764ae395ce2b8c18a8ae49663139c598445b88b64aea4bbc25d12ed2a6654c8b6d06422d7a5b9ce070546388a456c5411159136620a84d908512c669f990668b9b0c8c18e8b1a81231734048842d24e64b22589c56320b52c2658c8b1316120da458e4add874615544dc858d027d116621692a51ae61162568cadd15a12d965b98b9716c92dbe5b782a705423b425b7cf57054a3b3a416c82d00de0c7c8064b5996b22d9418a8b7696d3383477c82a71dd12d9e7d693db21452c866d3909296270d841b78b12963f245c5494b1986da0dcc1b38c1a80b301644094b158f3a1d1a586ccdd05463482585ce1d054e3d22403c8071be12c067628e11054a3c62576c55d0ab23c62575cec11df20a947064adb87ee108256bc5d3101d2af60f5880e950f26e41844a77937222fa538c3fb129925462de812286a7285c4a88b50812f025c1a94a67937e10a2528c4fb2309287e211842909f64bda50ec211253d17862f08554941f077c0f6816c8e1315944f846cd8f1e1b32382c35d0e0a1c22505c56b238127ce7378f6309163d6a4f8c5cf0c211c2e38593468e1b173c38649ef884610a4209850e93db1e7432a49eb8c1617ec4dc45958eca16524f4c295052e00442a1823493cf028457f49078f4e241a066c01d0199279691e83fc93c726e40f749e1809e094a4efc3fd095e4fa24eec79b0c912646116822f001e26424edc627074a1e8c35381ee93b3121c49449d79252122c58849d583ba079497749d38ba21c142aa49d19b0e1acc2aa49cf9572273618d8bbe939728e44fd8313146927262a7829a934b302c4d28c2e924f139c49347098e1215524e3c4d125ed2716240848b1c71040608090b6938737dc6fe847f1bf127065d592f6937f2c6421149bd937a121c2448f60937b3d7c2458f689377121473949b98d6a1ac42aa49b78bb607ba4daccb3059126ce2ea8554935f042426347398e5a1ce40f749ab8dae1b940f749a586362b424cfc093019917ae2f588c0933b1a9c374499b82b605840f4499994a20da453042d58d82156c16a499787fa127c25d499584de048a4c9c571228526462a08252931f12bc201498d8f361d1a4c4c56127e623d24c3c76f0eca1ba24c2c27321b5260e3d5910c85bf0b7c2aa49818e6219c24bfc57b12f525f6338855492f7157495c49798aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29841b08a52986700ac8bf415187aa05444bd4a0183f62802472c8e50d892c6e7758cf11b8a3a747788e0d1d820f0c345858d0056010c84a8ef316363b62616d0b30b392c7e345846e940b281418e8c72940b27fc18f8a0495ab2b445654ac9a7ee03024d5c9ab240d245e48b8b1f15aa0d8c5644b3b806e4c8a00bc019002d2a8e5518b3a96e7110461b4b71807218ba5b7d15f14452d8e12f8b0a85070a0c64a4b43889203243ed4b3da12a3bc2598c63f0a652a5e2e085548ad315a486d4a9593720c2a4fbc9f714460c8450d4a6d967a097c12c8e02832307bc14386b8802f005c0c8894294a326e41834a3b9e323bf41538e10942704fc7f649d996de2dcc71449d78c9e244c3288cf10ce23bea4dbc57d00ed26ae4d58ab106222ab24d5c31d062e2ef24aec6191359254e314844286b32dc42298a2285230d5c1ac829112a52566a1083af185a317a49cc0ad09e62cc2494cbc906ca3002486c54f1425040e081890d14f61144622490d889a114c536487d889a530a16bcf9d1daa3e6416b8f4e8aa7154c0dc47e38c624fa2233c3e708cd1aa60f18c9c88d3111c86042d985b23bda18dc63f1cc1030603780c100de2d0c18d8a9688b71d9c1dc43c7999612ea179c2e726aa1bf2081ca7f18c2113c62440ff81fe040a16cc63f1df102467928eaf1d9a0244797418993ae24a424489d882331dec3b686e8819f2d146868b4a81830c8c67040bd8706070205dc56d0b9e1c9430840b7a5ee0ad2043ce5308f2396a025c56d19bd01261fc804b0092340470b8f11005e021c0679027016e31943f18ec725963cdc2b082a5078d02de96580870096463405d9027256a033c0248f110786385c0178035213e40fc1fa8189017a0a7c2a18f1d1d4e03b416c804724be2574763408780923c4470b802f010e3bc49658f370ac20f5401a912910b63cd41fa87b71a0e3c72043cca9152a01247888e17005e34049658f370ac20f5442c87b307ea3c7481f90cf2462150c7539309085610549138d1680f31e6c374404b80f20c3c01a912916da40fc2ba89871076150c2a080491e6a4b2c576909f053e1aec02592b5019e385c788802f1a020fd41ea8f1d0182218c42d857b0faa1edc85080a50006494412d808903263b1c7538415023a0ab40c490c30d5210a42808e59243a3c0a03cc0491e223404778903f2462151479c848b090a11fc72c8f3325263cc2025c0491e22012c5b68ca9207e15142ba84af216e3ce4026c47f1e61012e0248ce51de101261fc83fb00f202dc84c890d05e6463c65483f51756116c01a909f207e433c043929b0aea012c02481190892013441d934d26a21fc423445db8e7e527a22dd18f0856176a179c079016e426468082f3266a409c632932f29d246343b380bb259610a49818035213e40fc0c480bd25360ddc2a18545196a105453382e310f90bce03c8b62816f116c0678079121a02dc965903f05e615d45b6883b07ea030205bc45b019e01e448692cb207e150c2a2857505e62db468084af0852497481580b7244d0bce02d83f505e5116e03c83f508b610ac49c8035207e021c2ba80491076112249ccb6d0bb73bac7068ef71dda00bc2ae83d510b21ecc98490cf1d39116e486845b096a098a22dc07916da4b2c664426981c2465205bc9ab023901e668080b704d2409c03c87a70436463405d839f266a4ad46be890d0dae0fe41fa85db259640fc619845a8fc721dc1bb924a8baf4d5433843cb8bae26da134c079096a32a405b80791a0228ec37083f907ea12bc134840d19f90aae1c183ca80f302dc03c918f016e340415588fb20f21eb410f87e2855732a403c83f5068a340420684bb02861adc155451b942e2d34234c453169509a6654839f0066046404382110092146c2248769221d01e61fc8345016e0e7c680846911f641e43d6821f09524a3c1348939266a01e48c680bb083613ec528895b1ee2153c0f7846f05fa256249cc0b711f641e41348d011952344a3f1cca9152a0e7c01a909f0fc647b41bb8fa888d3340451d80b7068a12ec8c680bb204e01e499a83f50d6e129c05e8469020e105449c8ffe9a2f345ca29447592b63dc432442ab975611d425340b787f20cfc1d183471a0212bc67285db259602dc5ff9227055626ae00e83dc816f4cd4370842920560e8c26884d324ba343c4d580b7003a4af22edc5d70bb626aa68bc4d1205533961a384af0dc234046548ce528a6344e8158d0f89a211c265bccb7006200bc6fa42d9856a41a414e876506b2501416c4d0d96a2310c5704d07a07e433c2ba8ea71e72096c9324b63a13228ee4868262877f11141df844284c72d8c1318a3b089a29025a4cb4b169211345a64d01a5964c6a67ec47120552db65b68a97168e33de190806e99e70dcc1b68bdc99df1e9c8f64ce3888a110c5d581dd03d64fb2670c3191559337e7348610945b28b41318a2699b31cf492b4cd587461ab42e74ccd8f36267258cc79b0e91278e1d189e2951f52145d547f18fe2153678b84d79e96122c72f445b92ce10a421180c103de135c20a42f39df238347758ef11dee1534776802f20ce158431f857b10b6217422d8b190f6e2334290842b0b360bcc6168ec10bbe4bdc04d842907ba14042728a8f14ca4db2664ca9507ea0fe41fd8ef91c1a3bac7788ef70a9a3bb401790670af6) (ReplayFast.packedGroup 6 0x17f45c983fd173a21a41f3826290d324a42aa86790dd61c1c434892715a226de06b8dff1c3a26dc7084b9d9e223cd46e789b71d4d228e45184ba90eb160c43a4b05a52a2c125c9cf091b8e3bf44db8e9e90eb0a7c43a8f091b8e3b0c77e808d0aba14ba5c8cda916a337242458dd896372c6c67a49af858e07940f589ae8c372cac08f861b01f60c3258dc39f0742007a19dc78f0b320cec3634b0f885e2c6a2a3c44d08a62952225c46b049a1624027844a803f151c00f921a94132c3c60e845314ca28225a2c45118452b562b18ad4968310f41fe46338c6607ba435c0c510d52ce602784489667436c60540dd8ed20372548c0df17fa2a445d944cf8ece133a506c44d1419236646c83409547303c60986a518a921a64348a6515462f7497f8bd2965b01ac17041b5836a06cc0f44b2b80224d72591c4bb0d9b3ffc51491bc8c67110431946458f1e19143664b1d87ca12ea58dd14d00452c1e2e09116960b186c1864ae3893e2c7a56ec6ff29412b56046893695272c7459c8a93194a2caa568d4311bc611ec6f24acf89ce4c62566caaf157e0d94558492992522f5a563d2c127c62b1a564cac909ea13cc3078b0295932bf427c860f18012b1e1ab83550ce64d62560cf511ced2a8e5608ac7159e07245664a918c323702536c45318b513760c284dc94cf2cd42768b2c8c8716643214a2994524f8a529c421087a327a514d2c120d9286e2cc8d28941f146c5a68b4b142e2d0430c94ca940b183c34649f79fde37c24e2c85114221144591477b8ede1ddc3bd89d093872bfc602836b179521fe5df8bed15722bf43528c7c8eaf11141314511863e2a42271c06f15660c845e844bf95a2309c1918ad4894731142f641338e0e138a002c133097200120d2d2770b3a15f46de4133826618243ab413599f601ba099c5110eae4b0c00284bf041a04cc86881ba82671d5c96187570946001425f90bf026a04cc507820d21a225340d28503083611c443f93cf115a40aa48dc9c3138a38ac71648d5822a045c0d984c7133522ce4598ae28c3b010c2be8c2c897f12fc288c4a3275512fe251861d000a12dc25180050cae18042fb818b0bc6128c13d800518de14445518b3b264643444a680111f9e44fc1ca8a6d097d22ce582831f06222c1a417c43128f912fe637859522a60d6c8d684be8eaf128c32b405980b206fa355cc471f56155231ac4f309ce31722ffc06f17ae0c545df45bb8f221b12049c093133516be3238746894716f425145839c1e3c0c06b8dc689470014091858318de128c4164583824618240028123094618d4894912b0022004c868894d141e3f3c2c18c4910dd160ea1f8961167a001463786351dd63be460c83b51dd226f423b8eb91f824f62251d1ad0d62160c3ab8960831726e48d640b18126246a002c005096a02c413d818a8323128c0c8418b8bfe1444058c5bd000a16ec0c586ab2132193c2fb85af01611aae2ff818b8b4e00142dd90990c9e1ea48c886050c12244c1ca818a8b7716e435540b18b7626ac1d1882f025e04ec05846e9940a27da355c5bd0d5617fe2ff8b6c8d5700143d486351ffa287c77588b31df101667de80588d171a0432c45ffa132001600286ab0bfe20bc3d186ad0dd219b432ac8d50cad17fe50d86090d5609ec31a85ff13563bdc7758dc51d3a366c61945ff800a1aac3d191f70dd219542ff8a1b053e09ec31a8d5d06ee47b408e8c490d1652043358b328d1718d43454a1b8d5609ec8d186ab0cad275e85b8d0492cb0dbc7ac46fd8dfa27e24b1c96315491e2e3c594070271258e5ce831317211bf65148a2a8d5716e400240b18f4602c437e468b96a22d145a5896312ca0a0c57045a59e1a3c2c38a8f06800b1694002868b04f62db2345c5a50f5609ec00291531591177e6fa80d71cb10a967308e4b054a37d22d2c5bd000a03049a284ba8a33383476082a11dd1001600285119b3618d45338a52800b177c30085f70c120ed42c9864f0ca216f42d3891307e6062c1af851920de2b7459e80050a222d6497a868b0ce240aa002c9130c9e19441cf858d000a3bac6e28e9d1c1a3b04a0189d71db23bcc111808d0ac603d42d245198bbe193c32885a70c1218042fb8cb3245e1aac4e884ba831718240c58e0d1dd23b041508b1a831732cc28c81e503163f3c89f45df8bbe195a288ca1b0a22286c511933d1431177e2ef8b930c6a31267758ef918330ab4459cdc51c1a321c76045df967a2e4c2b582b51166169c1f98ee912c20ed421484230136306462485df174e26f22efc13d0bbd31263ce89190a023ff47b845df8846177c04d842918924594a359109081a008c14e81dd0a1e00dc9f84c498846026c4e384a7028200dc3468d04937b4ff451c49bb937a39b44dd8e7497272cf47758dc51d3a3be402193d5167f095c0914a679dd63a748cd8ef69167195c6ae85bd11660ddc1c287ab12c24fdc2d886592086084434691290026299c17086ee91671eac82181dd1f9e3bac6e28e9d0056088c77c8561078616c41f986591de23bb434090670afe197c42c87b311664b242e38eef10ee3b02536ca6d17260a8459f4a5394a6389a622d00907a92e960f58ba4967f2cfc12f82591d3528be5158a2f064227e2529cd9f1c4a00ac700857d1c4e25ec712499993320dbc5294c3780de2f5c1908ab894a7)) (q (ReplayFast.packedGroup 6 0x1da415783b703ba0b2c04e830907ea11240378263283a3bc2184c9e504f5027605383b9055e0edc0ee81db03b21d9c114860d0bfa0c2c1848247171220a416e809d08360622179c229055e029c307829f0f5e0bcc2d683fb07e609bc414863315ab424c4f9ceeb1c1a3b046e28efb15aa3bc2319c60d0bfa51d43a942f38c1e1ebc11482af014e18cc1fa90cf05e6424c0538b6a8ceb3bec2458e4e85e751d417946338c1e1ebc11482af014e09ec1fe8633212648f4522826313e518ce053827b07fa163c414923f0c1a17f430785e3137251d416e80c50c66430433a8da6818b10448a680c5277e060400f887485e718342fe83a3195626e43a9830b060e00749148829174a0bcc2c88771252d1d4e1d18cab13721d4c00e922905e60c1a62acac91e0d2e5e5d2830896ff175487482ce8f070cdc10b44fd868e31521b3cb97178e0d9c5bf42158f3e13f410a42c385864e32349d3150d2604dc3c14a918a961ac409f424ba066092c3bb87be87530ea4781492598ba01ba0bfc20d10de3de40bf807d80fa24924aecb6d28ea424a3bdc7670ef507260378a910bfe4ffc0e48209062a2572548c1c919d22a441038a4098bf082451c4c5596da31520d0c25903412b1e104939092bb2eb44ae8bc09493007c5638d0486330c7c18c8a488c5f00dc3174c5d97620c845554c5b95ea0c845424c5797b20c8455d4c55823a2daa07fc0ff05c123b622184450ed223b2316c3e70c5a110a621c18101390bf61d182fd0b9d28a61598a2896472c8c244847b1d1528a65148a05896a281462381c11885312656482631ee9311e20e80a6988b0974720444b9f921d3c2254a298566029c5148a05083a070425b8c4380da30746194a2994520d1a619ce59185b3ce42448f329727111c2358b929527110c222804f279928a62fe860f014e107420c8a050ade0c3c1ec826b055e0acc0e0834313722e94036830d14520fbc8de8a93154602ac0484c279b7e381406b8ec698472c8c7ce84831d1907265e38bd5177a07245e94b9d9e66374c06b8e1a96673cec72e84831e8d2c8e7488f9f08fa3e82582d2cf030a2cca502c2b3014e28140b385a2940b029c20c841d02ce00e408e811f1f7a03e40df821307de11141318aa2924f249c5024aa39e723ccc23d8f3094ff2e741a04a7380264a642a592a28d671acc4144a4f82d60122053c0a7146705ac13a804888770634099408388762972040c083010201221d9c3b30f5d151e21e8420802f005c12840a7814e1b9c2a382770566270e83c84b7068d23b60ee85308c8b1a6c32248ad9482291c5038c43146d151e30780a70a8e1b9c1f990f1222e038445688e3055e0acc894801311da12c44dbd0b7205523b6591834490ff23b4171478583b6129a3a9c2db1609190e6e38efd0b063c34a018f668a8f09dc053452ba496338a1aac355097510ee2a38a5a86ab4d5c1a142dfa496026c16f433b801e44a2053c355014e0acc83c433993f628d450393b1148d029e15980e5014d083e8fe93fb0381029e1aa8339221a1da40538167041e47f461181c0841f0d5419c860f041e059c65840a786aa0ce488687690f0a39c41968c4d0c1e0c3c19d83fd1f9212c421d851b055e0b24037832d177e2ff40538bb2887710ec2298209154601bc9588c048877146c15782c900de10ec60e93c7146910ee5278a7f1466029e2cc80a686770d5419c843b189a183c2f1806f061e31341968e7118022d2c5df8bfd0d3a02ac19d443b86aa0ce4196830f221a1e147388c4d0c1e178c21d87530a5608240379339178114ae104852b00de190c0674753841214ac30785e300de033c3218c04887710ec03743398c1e0d5418789b706720ff41ed8a730a2e1e9c37084af23da1d4c2f18c1d00da0abc287902b10ea4b0422e89c308a621fa3a9cc1d147a27ec3a98a409847106c407826294e70ce453983fc983b2bf4503845315fd29ce25d83e504c50ce61aa8c1d0a2e26dc1aa87a723da0ce430785e307fa3f2437080cf184639642458f10819f033c507443b942e290c3218a72819f10ec0674a73940e29cc5204c239d7a3e8c12e8dea983b183c4db84bb07fa127c346902a98173a9c79a825d1b9d18d631a8c6309da315a4dbc60f06aa0ff408e91ed0ece1d943d3868d0976127c1f58829136e19e2539c1ff0a55281653d84ed14e50d561aa84b71409033682e862f019a0482502c2b3140a302c1aa84b5068d302e1148355183a084c2848c0b0381307630789930bc6047443a801f158e40aa1c7c38f24a5306628481c098273c4c78d847b1e2911a623483fc981f513423e94509817047c07c81be8a5f001c2974355855e0d525cec9b911b10d560728355140b1b845024b93888a110c064942c931f263c1fe4b33a17a4b3c2a584e086ab0acc1aa4ad1893e11ca325cca70c95282624f90c0936f059c982464b8c96152c2014869803e2b1c0c4435586aa21a4451ca29205521a61aa85710bc60c3c30785fd28a613941fe887519622824a438503172224a453288690d761b5c25784b90d52228c12b826b136e28e2451c33f194e0c32434c86904d6228c0b484b102fe33f2504c4e50a1e4b045044869868e0d040ae84b113720c3463a8b3286ab15c42f1830f0216059c8308037248a095c08f80f901f603f41aa88a30d761b5c25783330c1e) (ReplayFast.packedGroup 6 0x18242f18d4304a220a4335866d152203044d58b24818346d494d907f1a6603046cd80ce841f4a0402c417f8f0e1c7209fcb9f114904be62f8bd680b3183c3048058819b316c03740c5940e290451c9369148d029ea3884a92231016605383d900b2183411940a793260164053860d207d029e06280a7025e027443784b723e6178c09f850f2582007c2c188ac818b016496b406d9e7611fc7a34059825e027402c841d096e08a415784191ce228a404284b107ee0fbc13d80c5129a21bc03640c58e4239c4514860d02c203142a580cd024200748db8851003e1d3c62440cd8e4228a43068fbd1036310c08a882309ba111442882e105ad031611b8cc70c1a20a44a98243049209c40664059855e08a4097809d1ce228a404285fd096212dc0bf80c5106a09bc1f9805910de04fe4348c5480b305140b0815b00b204848db801f0c8504be3048a05025d01b6222806c825f183c185813f025e46d425c84b5055e421c107430b827e04bc29491b50b7e12e441d84b503820abc107841907de110c036420f838220f462a413fa5ae04bc29485bf130e20ec25c84b5023a04fc20c85a325d6138c8cc82af01f60b5a09fc4b9165604742df883b130e04bc2fe860d0d4e3efc7de8229055e047c9078851059603e407d83090b2e19e41fa8cb8825f04bc2df829f236a14a420d841d0bfa183435384b5041e40fc15785a9097227cc4d588a30616111c09f420f825e16fc895412f8a52183425a841d083646d414f85e3107612bc25c820f00920ff41578ca70c9627cc0248a0f1356302c0978abd04c5083e301883b0a5212d420e841b236a178c157820f0a1e4b0400f887507ea09b45db420f841e0c2a301d2d7097212bc41d89870bfa1834353811d083a183428192cf04522cac08f80f701f6214433c88290d6618ca2fcc2bf133d14a630185f90b721a9c58842d791aa098c16b43e7846e331c1fb856d0d1a39a494584190db60f6433685290bae03241f393cc91bf139c2798a6c91ab2b3c4958c00907b047443447539922204c08443b98772257a3a7c74f1525032606488de8bb30dec944446d81020392161c5d9058507261e2883c818715fc06141b3803a11b20bfc09d096e183c0bf850f083a106c7388a29010a12c41578229018a4b041f9826f003e2eda0bfc41d09ca027425b860f1ce21ebc51480850c1a17f425885e302fe2354281815b022e06cc08a82af018a16b41f9883504de206c3a98b0f04c6072216bcf751c663b5415082d6927324e453348d5874a23540bf492584123592428c5fd152a0b741238828906b15944914823960a151485e481b93a63f2a359c3f5219e1642319c5ad04f6090c18443b9864230221dbc3b9076e1da48fc44e38842133e1f784428647028452541538646054a1f3c9b9172d037606e93a680db01b4619835b90a227142298851141a2712166cb2f09ea139c60f42159bf638ec2418e36813f0b344da81e52175027604e91a3013e41e41ad821484e3204c0df4215813e12a404e83e7267e138c28391550bf6182c06e84cf0f3e08540ed89e30e021bec323824723de0b9c00e827089c702749619453013e0274254890d09f611bc81543e787ce141c8aa80dd0f3e085428581df163e047481543e7a586243460c85710c22174c210806f09f611bc682891b18b64e240509400813f0274961809e84e316b464f83e707fa09c42c843e98ba621ea04fc09f06b70274a4c409fa8a6027c20d84bb06b61cdc7e881dd0c650d6e25d841b013e0d6c195809d121a1acc287887f18a232c41318c1d07d251ac1f28ce309c60dcc5498bb68d6747f4319d17906150d6e04f839f013a18cca4f83b9076e1d9c3b281d903b6077448692850ae208d48f48993106a1844007801306b6174c1738adb27bd18ce04f841b09760c2c8bc83e503ba110c3b483ba89c72ee46028a471a4630021f4cb87144e0bde2298b84813f027c04e84bb2056127c8f482f384ee0ff209eca651571027e25d85e3061651ac1798b6a813b0274843809d08320fdc1f783f9083a04f483c88ed145209ec11b809f25d6047407c8213037d027e514860f0bc6070417b895d013d0bde59e896d137a39aa09ec09d07de12ec17b92eb0b4603dc09e86b3094d0bde04e841d03822b24799806d1839027e0379401124a315c27180af0f1e1144411409d813a183431984a9023a2cac10982f70a12027c8978c9f084242b496787670eca1da4224846707d22d7433c4633813a029c319829f1dd63bec15785631c1a3b04017808d07aa218c3ea9301015118ce04e80a7103618cc4ae481b813a029c2f182f30c67429c08e44fd9f763d82179c06f186e50044928c570412186422989ac813b029c04e82f320fe306427e42f3813a0124053860f0bc618cc1dc83b7214e1d943b481d903ba0abc165835b00de033c45682f329a24452319c09d0092029c14f8b6d055e27ca179cabb13f62ae450d8aaa813b029c14f809d20fe0bcc1fd82af15aa0bcc053826f055e18ca179c0a7013a41fc254860f055e08a406280751036424c1798a491dd1206e053809d095241fc1578229018a433c319c60d0bfa26e44518306818b183c2f1827b07fa015c2c783ed080620a406282dd04a90bce109881a813b029c17983b9076e1da40ee809d07e61124185c2631961027605382f30772))) (q (q (ReplayFast.packedGroup 6 0x35c29447858ac241323bac2772251128e2b084a28b3b15642ce8265201d1db62e385c51da51dae3b387ab11b11d961da83f703211d4e018802f1bf91d3e0f7815523491d1e307850520f51ce60478ff31fc646fa282c60f0c1a5124286842507123ef42b9916d125e0fbc28282b508924bda390c76b041a12ea38ec3d113d916d63cd85ab0b6a16ba38cc76719b518361c4860c8e1b079c51046efa87e2c52372d12b0c5709dc31546d7861615d44be42dda1262daa080c10103d101b660982dd00d91ae64c387448d670e4c50e838c85f315142a082f88beb1e742b387250bea193c4c08a968d530f2449f443f825610fa1d7c177228d0c7618e83ae8d4f080c34d832124fd073e34d86f108be4734446888f113222e40e7913a8cf31bc48904667a2d20124072464da56e0472170c2e105c600744e4464b8ff226322a8d16f0aa1190e3b4870c8c6719fc9d2936e8c5709bc13c80048127045c08a80231026024a306c50d0381180e20e80dc8bfb48f459c82548213079408445d180ce3e1494e44dd89ba2ae41018bd68b53177414c4553a15e2bba2a3cb23184514a631f897689bb08141058ab089432bf40878ab88203128408044978e32125c7a644db9e8a1c5c7a3444d972a2e821f5c3c5008a1ed21f3c55f0ab23d2a11ec57d047909a636e826887a31da43b887468767397c6228da88757332c6d3436780ae008a1aac7c310e10c2e2a0895486132f6486b8bfc85ff1dec25342fb97022e142268b8685e71db43ba42b392d22f02139c3e717c90926a158f18821307ac084886a842707e450041f184ba3d2a06cc1d101b106461248275018b031412481910b7e0ff436b84af00b215c49618235001e004c0f887430e061ce42a389de83e31b84184902a818b064412485bf0dca1b5c25783fd018a01649428571046a18449d389f1001e174c0f892248323064402c80c524ae1cc439f8cd90ada084c25b850b11f614c434790d5023a076433590bb289a0d9c1e842138322016406292570e4a1cc42b6821309621a3c86a854f0cce19ac139834305fe36049ad89e284e7016406281910ada084c347866b0cce153c86a92570e621cfc124839f13023f441d593af03ba4d6c135862b0469084e25d821307e6084c02c80c50322495c2b6868f0cd6152c66c82350842003c9e7843d130233e468a84791a21084e17982488323064406284b7013a084c28587431b09084e0c880c500b2092425484b7013a09cc1ca912f0eca0e340c182130a124a1499f82fb0b6e21ec8a185d310ce0acc239818885f70e341ca818307460ff402a83ed22b20bf489f894505f6275428f42fd847e20e2139c8fb0f5a1d0c1f5419186160ecc17e819104920d0c1d184bb0d6e1ce426d83f304e60d542c044db80b212ec1fe849f258640aa1d9c0c5013a0c2e25881670322182c02c823528a6004c2808cfc85fb06441248f5305fa2ffc18582f285fb092419b84ba83230ecc02c84db071a0e8406287af04920bf4198819085fb0ecc06287af0ae20bf226dc0c507661ebc02c9285121a092404e8331096205a40b386b9121a15c40c893a70aa62c6a1d9c0c500b209241cf832b066e02741d98191921a15c413b8611274e06441fe43eba50a24341cf832b0d7215c44f843e799e62e8a17ec059018a495c8a18611288a0bf217fc35509760d0c17f84a687570cdc7e8878509750bf60628059013a0d0c17e928287530f944a94083810630942298b4486af2efc3518bec841f0dbc32640c58492016406287a303ee16f49c194372792277a062c6050d1a09242de83fd00b24b0c062820f0617127c815420fa58632b2062c2490b7a0ff41858059270608d400780a700260044961859522a61814187820f0752464c1d58839227e40ac941835708e244cc00f858301890eae25d93cf0a9626da1d4c3eb093e19e4489430b84d60922184cadd08e2140458c42dd890a11e47a042d79472299452042c9a282278416442b3a6061082157cdc901ae3842138cb27166a113c50a416382c60122124c0592345083e377849f223106462e881910b9d07ce12e8ea883c727d454441d395862b2a0d9c67f02050166159860f00b1033e41986a703a5030e220825481830fbc222405980b24b9402c80c112de182420c81f3019e15b41578a45083a4a2c6a1866d09b612d416b40c1818207cc10780cf28ea182402c82af045229149bd928b0cda078c08e811f036612bc06185bf04da11a20f1c1f3055e016406080cf04524a2c2df937b0cda26bc1368d43131d033e060820f0c1201640f180ce83e71a3402c40cf80b2033c9bd80c1041e182415780372516350c9748b2b023e0b7400c825501871a341d584b52516422c2df91b504ae0fd412480c307a23c1a061c929018607cc9b040c39dda3bdc7758e0d1d3a3bc401780c28493106c5af8bb726c224a40f9c1f308a6272a0f9cea71dba0ea41768bba819f0164304820f0182033c0f1c3f90d1a0abc1f383aa819f016434686db0182083c734856d03864a2c33685bf236a350c9bd8609055e08a484580cf07462a1c16e81f303c64532067c0cf0d5247f40e0841b0612310c03a8752819f007c77e8e5109023c12060c2af00b248142b692e501824a2c33490870d1a08cc0078a45074a055436e89de818301642b68233001e421c8309205041e) (ReplayFast.packedGroup 6 0x349c9368ced05da33e40ef81e7195e121c68a85a50cd649840dc927b19e9065e67c816d19e2052c66382d5032e33b208cc1191a4d05b65198cc7029615f467c855d07460e7c636804304ba01dc90c84908233046492c414b84fe052c67c8cc70742077c0f383a3074a346467a8cdd2496340c0b682cf052e0a546908c8d0a9e007415382e919da07b41768cf111c618aa0f6c2a707420e8c1cf8b8d171e0d8c1b2873882db0e941d0924b1a0633d467c8cc7053e05b4646802f011e07b40c980a90f9a1f54075886511a2417c4bb926319da33c469082ed0b8a102c7f28cbf097a349c9048d1083db05b44718cf502da331c678905f1b2233b20b6c70d12ee0a144bb8cf1195e07b40ef8c6d16b205340b68cc718da010c67a8cf907420e7c48b860f107a3482142c70d19ea0a142e88c8c850b33c465783a50742492c68183a3073e498c13c8d21191a22cc49186dd1a4d09fe142834b1a3234842a88caf12ee33c40f683a103be0e948668c6d02da053413f434b850a052c82f8cc707420e8c68c8cf5191a33b4690897712ce0a841a58cf105da01645c6428584fa052c2f185b5056a2d9c8e2905f19ea349c1428cec8c5706e457485d18ba232ba2dac5b512ee34622dac5e3029607b41d081df07460e7c68c8caf19ea33c46c4862b18da05b4676814d1356424c91685b5159918ae13e85e319ea2c3466383a107460d2c17682b5171915464b38058829718ac68c835f198e08dc1d18c8d12ce052c41a8ced12ee33c46c482ed18da00142a880d7146920d60cb8cf8829733e40a58197a46649b441a414b99da32bc6468197198e07b41d1897719e2052c1768af1155a362485f497784ee2602315cd19191a417c676896706be33e466383a3073e15ac96288e3238241846908d8919e20a7c156862b0ac231b41768cdd011a24dc5de8977146926061d1839f0dce0d024bec0ef022525de103855092df171c251455187460e941cf8bad177a15445e049698cd648424afc585142525763408627152230e24acc49f24dd255e3cb8c1092ab1b0412f929c8e3b181438e493fa9324a042828bff14c619ac49f8f451e7e11f4730494590d6111249fd08704ae15dc988841707de375c70f8f371e4602cc796492f950a2b840308a068c3700dc0b386e10c9a1d3c30d46678cce09dc8438f188ccf36246eb856b0dce199c86a892f09163d323e7c7cf0005199e3738775001e09dc091856b127e199c3ed90db0c4e246447592e5068d199e49f892f0cce1dae70f80d71e6d199e3738277024609a4333876b12c223648f6828712d924fe13b908711c60922497c8e31cc10a8e15182a71c1124ae31f80d716a5248e15385c5011e3f947f18c3c92073ce406b8e20915b09748bf4779955239e22e8c19d19e9157e02285d080cb42ac43b8c511381001e06b80270f961f54032800720350a1638b855f0b8e4a1c464881701d6198c14240bf878a02fa3b7c011197909fe5578aab04fe2a7a15dc61905751cb612c8e408167011405945f98aaa191c2e7874a863b080c18e43af89de0eba09cc4f3027117861bd8d4e842707fc10945d5809e17e2290c20b0a422a348b48ac682a315640a84597a1ce2562274c2a715bd138e37884e90991106631283b50f46138c338899c87bf27dc98442ab8a060aaa16ec4cd07be4732102c5550826178209cc20502710a660588298850f0a1c32b83f7076a31bc2d882870f5619643108ffd204a47ec1cf823300224f4c26c8778807300e47ec4287a3f64b1c4c141f98b6e248a062c1f903f607f44ff40bb8f3e48bc23684b5096e03143b780bb0e5a027210ac215050e398c23e8e38850f11ec2448df8831311ec6d740c5a2aa076c28388fb0f3e12dc25a85970c16142c917846d0baa22b420c80c507fa0a1c4d982dd0c1648bc3cf8597115a10641fe82871366026c8aa81d90a0e12dc2858c8314a6260408e8188915b141ca4c84208b2f141c23683f703222b6c305922f0f3e141c1fb90d90e0217044d9915503b6076447d84b707e612d428585d510ee026c5d5859705bb30fc33b8a87023a0b72451d37d20fd07563c481d49133375406b8f3489c7189411c819108321074271487f9072163c5d5487b830a103462784e090eb15b402c86108a5f15742974871800e4c9a059c08f004e035c05993368a5f14bc993486f9fc6403a434d02d10fe30ac596486781ae4d0a428c0d71785169665784811a2102ce43287b3008a10b405983e08283050417f44fd8ee241cc7b844db8fb60012183d0c1060d125e2d2849709b50dbe041810306de28b222dc45b09fa3da222dc45b1eca11fc7af445b9f7611ec7ae44059ce20cac853840521220cac22d8ac4907b1584248476795ca2b9a30dc343068e09ac30d4409a3aa190c204474f8ece1dbc3bb874e906b349c23f8d10905312e44164823a49a0a723bfc46d00b11c260378bc5062a2f72371c5550317091c0c5464f806e15d497484b921a90da63bf87690eee193c384436186d22f745c58361179d0da63878b7d06d20dbc5e3418786fa061a161c443058611121ddc6e30daa1c2210dc7a104360eea40dc5c7202e49c23e1c957215d075630c85e903a9144e1cc85128397117c27381cb21fd1ed61cc84ef0a271be4289890280f31ab403c433b84de0cec3ed47af81ae23cc96f949a8a53)) (q (ReplayFast.packedGroup 6 0x162c1834595871a0d8478692591e110d763d188b9061e22cc32b859518b2091c8a98f290306180448982db06ba44fc00882348f4700841878a1d2125052e227814a8cab00840dd868c80430c3c45987a3116e19542a78545133a169401088d12932475c986800f13bd234630488b68cab0c3c4598654917322cc32b830f11721e8c50e88b313561ab466a8b110ada1ab458885950caa276c3368a90917752740088be691730c3c50e8b6c916f195c459c5b9061e28742de8b6c913f0fdc002489382564daa3f9cffb0fe5189631289b0841f17a4107413d827a2ac243fd2f12025215e2399345205920d623892cd0da2006409d942d0619152e79a825f1b9d09562a58669058a0952411c037290206ec09048078efe4712345c4df1fea350c38345f59126159c3ce85f50d15200e16587da8e6b200c65546bf9f8e143a120c2410d8515ce34386850d7e277223ad3e310ad0b9e403920285c71cfc9c087410cda15cc39a82e705c652a400e868f08ea10923dec40f12a51ee661d868e833f067c72c473586fe5262386c5bf23291926220825088eb1cd439486490f7a11d20e7c7250e6217d438641bb8e8e06ec3dc873d0e7e47140e041bd837a073a400c1bd18051ffe0de930a898b06f426247fd837a20023fdc1bd11711fd60de87fa8fe706f43fe41d7837a075a3f8c1bd0ffd1d8e0de87628fb306f445d4781837a22da1f8cef11cb205b46e78f1d242a0fc453441bba8921434a4c945325861e02038c20d0376402c0f2807121a11ee628687470f035264214477d822e0e823a7c46d032119be162866e8e9304dc1d04087981e021ca2646f583ca0afc12a88232176350a323c11d0a16532459084ba8c6301bc25c85a28c0f189c54885890009175e2bd8ea28b234b6434145478ace16942aa453181fa493a080c4d5020111eea219022883310b40c4407b99a24e14238407180f601c41d0438187e60fdc13f83fb00090b1e15d905312ad0626953804526e100f61fb84b50079033e8ea85910bf100f628394990c1e06243cf83d70d1e1694321853103b6076425b850b023a31040ee87d707f20b1c1ec83ef210e0ab412b80cf0bae48a45878023197600f437a90931d823be47068dc50f5e3bc2163c6072931085659982c71cb611ec731418987ee18c428585070fae1e7c8aa81d907f212a40c4847315ba1d243a2860f01760e020c4c50b04320474283854722aa07647fa83f9031212a48b8841901ae0852318d32b22d506266f68e63031236c220cc96d147a28fc69d8a06858f2ccc23e84891e81087673186c11cbd033ea67821d0a0a033c84384b7096a455408e81dd07f20b1c11f8cbb079f424c59e81c392da393a067c5730f3e0a2c14483cf0e52033c36784190ae60a241e7860f05161e7c39481c303de18c42838f7108490f3e283879f0c1e0f3c3a6874b0ae6191c43f895b0849106644f8c828233046420c461b8232186a2fcc1190bf11ce608c874e877704641dd44098232102236bc1190dad1c8608c87208beb04642fa40938232024a396c11916e118be08c862e81ff046407f470d82322c1a00bc119002d1c0e08c8ae2836b04640da46d182322c7a338c119181919be08c8b728cbb04644f843cb82320f2a2ebc1190bad18ae08c89d08ba304644cd45cf8232250a02ac11900a9055608c81548b8304643dc45b582321e022d5c1190ef9169608c86708b1b04643374565823217022a8c1190b19147608c851c88ef046423b44db823240ea0fac11903e907be08c81ee83d304640f4410182320402226d129210e003c26d40ad815a24e21dcc045092102c608c80b105390ece5848ae9173611321d2c72d1b510e8e08c865c874304641068970873f0f6ca0c436382321704220827a8697023c2e2942685f312e402442a184ae421c150834b03e2095c024816505f10d2e0f8825724090be63f88b6a85e712c423942a184ae293c0f841f386820a1c1a241f18542095c843908d05420bcc6cd82f90766122c24081f105d207ca17cc2a105e6366c12b8037200e07c423f829903e50bce12f82591d5507ce0f98f3c8543095c6dc8dd504b6366c8438dc90542376480383b309023744174c66b14c50a8612b90871b9219ec150848b07650a8e1538fe48543095c6dc8dd504b6366c84381f1006e372423f8dd10533059c90741f19bb207c4757429784d60be411942958232159436c86d10b56173c41989f0850b2eac43b82c284ff18945d58b4283cf09bc86d41e385463b5c1508e3e83bf046414c4157957e0dc454240d983f6055c3f987f504c21f6406c814e83a70a3c1468caa8373160441d41979e6a3bc492c8f3882db3cd42bd8f1c82970ee40e98ad8818b03149cd81e2823304640b68cf5029652641d081df03ce0e7c236805905e606fc00f4119829604646789499053e25dc5198c6d1a32107420b8c8d1a42340c0138d0b0ab224aa0b6ccc7023233c45198c6d0086052c843825729321c0c1568d21191a33743d78d0a8233046468c83f7029504661d083a302da33b49168593061e04620b6ccc704b6164c187814b046e0e8c1768c8d07f209ec636904f248628620a5cc8d0296331c0b68cf119f2065c2928c6c832f065c69381b9200e33e4017814b198e05b4678825b0afa0e8c1cf8085212607b635d81588373331c0b68cf1032e) (q (ReplayFast.packedGroup 6 0x3cc49188dcf0dc24a3c3468a63243e3c0c0dd87330cbe169479b8a070c260a9c06884811e2232ec4a784171d4e3cd41f78f271e3a171405f41959c2e042c0cf819d1e664a3c7814173a4b63c7205acdcf04063a9c76e825704de3cd402080b50aee05341f78f1d126a1f043e380eb107e32fc66083271e623ce435d86ce816b095c1018ea704de010476e82ef05e203bc113825707de0f4c79a8dcf029a00a41878d0902160fc478e83c5126a01143e087c70f621ecc3ef883f254e044c05a8173032a11f479984171c2e023c79341958936223444a88850fe207f40cd83290d821232020cf351b9e05340858f110aba122c24087551e723cc4335803f05d601041dc8f1c8083282424f923d24ba111a01fcedd01de3c440858755029a122c79c84811e6219ac9308f03090e00a4684803f02261f7c42f9252807f053401480ef033206540ce803f0f821f1c075883f05a60c9c3c98324807f01a4000803f00821ff2101cedd01de095c17682031b9e00a40a68043122652e2101c2791e6a3b7410182d51e71080e2c9830f046e09ec2ba820304da3a9c13a8ef11dba0bb413c825707f23c442408f310cd6097435d92350a0211bc24a849f0b423c7212ecf111e6a157476e82ed0afa15e44188df107ea3c7210bc8270571080e08583f90ea9065e13c82750406065c2ba90d484071aec1368ea704f23cd42be825707f23c44018815883df020486741238e7a0a5492b409f8e4a1522026c46d0e861cf430785fb0c16181420e804d13d6027c041809d0dc622fc16d906d01874704815409f8c1e468a041c5bf00f101363a181ef042e143420e841b0a0e1404302860b0bf6183c236809f0e6e1cac39e84e5018616d431589110da2013410183fb07e6110c535808302460c5486b85831495080e1018a6b010628b4091835b283e0c5486b83228407111c31685fd282a0a8428d404d9e72013478840c383de1074280873d01863ce4788847f1e6232c425892ce818707bc258860f0c261d0c0f78217083a106c28386050c1611b404f84e50bc6030c10191c114e20fcc3ab420384060974042941505870ff4234923c84bb1aec5aa8b5710860c42101c257063e0a84225808281871d0c0f782170836141c302860b0bf611b404f87370e561cf41018ccd018629ac12b844b0541080e0f7850d0836141c302860f08da1d0c39b872b0405030e6668a6b088e0324061941506b22d5a101c217097229ac22380c901860fcc22282c3176e07942a941ef8e86527c04f820303de26aa101c6050c1617ec23687430e7a333404e41ef8e8611b4302873d0b7e027204fc60f0e861cf439b809f0bf6182c4ce860508da027410b850d083a106c283820303de3ba40918ef083df203c2238443271a0fd40f742038e861cf439b809f0bf6182c4ce860508da027410b850d083a106c2838eeb1dde3ba47788e0d1ed64aec42c8865024610ac22380c90c52491c76088bb16fe0b3c0428fb904f5048e1ad8a2d06da020a04fc6050e6e1cac2b287430246445c1f982030b6a11b402c85fb083627ac0fc855121f6016404f8b7f16bd086e08e8d631c9d080e1fd841d0e6e1cac2b28123222e095c2c987430e7a178c309850d04ba45a410d811d1c9e358c59b91692272080c546941703fa12a43228a8a84bb02740a28dc5167a3bac5898efa84a7148400d8b16824716fc2c9872b074612d425c850d04a6016409142538c261d0c2f1821b151a04747278d6322722cda0f7c51913e506be1398c16827b04749bc86231c9d04ee34680ab1cc504b601385590a5104962ac88bd11924a742f886970dda19f43c3878125a502fe04780270ab20974111857b008a0f1405f853f17e222d45e690150f821f3443988090f0e496ca4d9237081608f410081710de21312073c08f117210d421b802704ba088c2bd8045078a156463b8a75035e31fc31e880d101620c4404812d0f921f4c3dd88cd117a22d492d949b246e102c2f8929d0d3e119410081710de2130416e405380a62504137813b0286259c4ca80e7024a07bc4a385f30ad203844eb412580a616141da85bd0fb6094c0a184bb0f52016481240e78b72014c2c285bf04a60c0425a94a30b0a014c129814303de26542f989471c9e259c0f581db024a137409e810f0606039c57a8bd717b21e5480593f12206229444b850327cd039e36c8b4b17fa13ac0738a408db30c0c532413d827a0c0e27283f7137507be02981ef028625020f7c0531282159c2f9830103de09bc4ae897083df07bc2b386d912ce079c3d484ba83df0c0c0f785850a8e177402981eb04de200a4b8c6dd03cd259e2c2826f0bdd1cb60f581db0d1a06ec3964343a1260d0c727419f833e385a4adca3917b22ec46948bd692af2de45c28a271a522e1a4a1caa713f22a746948aa492731c5472e49179e72120c79847d997b22aec5bb8bee820b04149ca4319877a1f62188cb6f06320c42295cbab0a55244e41880eb24f23912259c4b3216d2346050891a8623288c52f8311149922e693992a68a931cc40f7418b8a8215240c548b797122a1a3d1c08100b247a232ac11d1cc5165632d87650cb107c62ca825719ae012409181f08b2b095c4c84021917246cc010435d861e08a413687bf21250086010830f143a22cc0dd865506ba16522c5cf4d0d823d22183cda707da) (ReplayFast.packedGroup 6 0x1b24044809303c602ac122809322d23fa408a8117048a1d2443586c901120bc408584b703260c0418e8310827f04fc9dd431da2d213cc2498887115246cc1318522862328ac27989248603178c64d8ff7262d078e2f182f10216064c10580ab09e6435c6b281e319364c5a177d169022a045c0c58303048a1d24435823f046e06ec25b8a4100de2f8c5eb8bb327ea12c430f913d072e2fb482888270d36212c3b1871328b5090634682f101561db47178e3d1b4a38c471a88b88317014404281bb05e2042c25b916927fe17fc10482d30e1202ac2798d6507a60ff2028c4b1010a056c120818b06020bbc87191ad07da1ac402886928603045408b805706024302120c15b0606090491e4303810a0bc413d430190d61df2178c0850b7a12dc8b4815b07e6031c17882f984c600fa178c15b06760bbe08a811710d610bc1d040c7818e1b0a174c9351f0a49da16fc0ef05da244a169c79918cd080e2a2820281070ccc041424b801e092a13fc5bd04fd0b3e01588ac8593156c4aa41e78ad6079a162c79706390b0601e843883170cc40c54225844a206a159c2df10ed0a8e01b84048533140c43d41bd89da06f214ac3a70b2d0a4e013885084f31e6c35c42658c4e0b22053c3f3014d052e4fe814b134900ce02c803323ad080e2a7866d14ed07f6a0f8e0c83db46741b8829308a907261fd889e83430e340dd838a833f17fc229819883372f6467b8aba83330acc5ec41978b4e306a0cac057020d05b62108423009a143a0b1c7db285a194a092c207017d02668fa809903d1046ea2984d32055041e25783ec81ef0fd413d40e78d5a1efa070d3790ca902fe3c683ad297d02d63c388e70e3d02a62358589089101de33682e30d21010613a8162807f010401f83f3032d00fe0208f11003200fc0938f3902e63bc405480f71b9e3c7403b826f1d4e068442b8edc80ef006401f81271e72010478880f71b9e05cc77880a904ae3cd40b686c100ed010600c8041007e049c79c81731de214c478180f71b9e0fdc1f7841d082e3cd478e8e171e6e3c9c2ac89550b8a0994151403f8032396405480f7007e3bc405a8473093e3c7424a8dcf029a00a412b811b0f820fc43d9826f1ff23a9a01fce59015203dc13b8f35007e02a41358ea700320ba479c82771e6a0c3c020825701ee373c68483ef083a105ca4c8f1d1e6e385c793829f011e171407389231172187c05c8f03017e0ab433181251d8e3b7440b909b069241b2020c0e10082065400c83f707de038472c80a904ae03dc77883f1020e02d20cac75501c3038479a801901ee00fc0938f3902e63bc4360863082e700dc14c412781fa049a070c01901fa3ccc0708f39024f19ac41140e187ee121478840a98032049c1fb8f1101c23ccc24280a881c3049c0ca817301ee006409383f7032a4a3479c80fd1e220fcc78e8dcf033619cc33b8edd01c21b9c25785b907463bc468781a11d4e30842988b931b420ad2070c19b024e0664070419b9e6e065409383f71e22006407b8dcf21964a4c25e8f2721520d2c70b4199824e06542d89060832b049c1fb8f110032396424580a882e71dfc610412781ee3cd4843803e820f125423940e5911e1fd2054d28d1e7101067998e59033e066200cc0191e723cc4020847f1e2101060208e5901523cdc3bf92c28153385c07b8dcf07de3c7402280411cb20fdc0b680191e723cd42ad8577006e3cc433083c9004e03947818587238208cc763829f04ae0894354859d0b8e023440e87c10f9a18f45e6880503924054052925b01521af40068711040205c40938c8881cb0fbc78e80411cb20fdc79a85771e62006479c866101ee373c1538717020e3bc492280e4820f156c360859112a9039600c8f390e2e0fdc1f7816d1e6a156c798866107923a9c11190150b8a041a020c91700333cc407b8dcf00823bc400c8e59090211f47888f3307ee107420b854b07de385c79b8f2707e23c74047845f14d20d5420540198aea3bc407b8dcf200e00dc32787391dba19940728f3504f605cc1f7811f100e3c7400e801901f23cdc70b8ac508c23b1c2c386f50ba204740dd8c850d1a5204160866902a905ce07b8ef102e603963278edd200e095c8e98ea707e6206478e4041808239640ca80e4832f03dc0b9c03f1e69046e0b98dce81ef28cc1fc80f71cb23c4408d848b1e71046e77880f71cb2046c2ba80350466333c0cd411b81ee396408d8f39032e481208dc0f71cb20fec0fe8f34820f3c9c20b8aa281ef0594024825707f23c441fd83f51e6a05b407b8f39020e3bc48e285751c2e0474595929b0e7200bc0f6835c820f04740dd928081ef05941fd8f35009207bc13a8ea71de20b541018edc808315d430d403f8b260ff4788803f1cb200dc0208f39090a11fc7998f310532127c07e847109aa343c5688edd1e72164c77882d51d4e282443585d1101e046c41d84ff0975010601b900712d215d4327811f0e723cc430d801d003203e407b8ac508f209ec91e8f33008206ec6ba8733023a058416240418d221a3433484af0fc6055201fc59307fa373c788848b09023ce479882e912b23bc4083854b1dba010401f82ed1d4d047e090811f04bb06ec972420383fa396407d922683fb3bc492c819705f1066e1018ea6833330b4072c2e91e62385c91880e5033211f4799419985d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc25a809c827707c419f41238e1e04ea089c639274103b655d83171781038608e81c281531a842bf849c8147087c821404f951e093402780a880ef13bc5fa4069a6520382005c0570f56196c0fb8811060e4f32004c7e1006225f400484811dbe00c43f0897d090e044c076800909163b9c77092db24de12bc2ba81b68013002401887e1022603b42408487108e042c005806912961c3c171807705c619b42ba868f038206d203bcf7723ba4bcc14f834906e901a6005866d001200c43f0811301da15d44a5822f0d1e3f0411987270e8e05542b9800f150a50b419a400b80d200c43f0811300161f5408583d3017a122c01880a312063762034c00900d211cc258804880d3042c1e9902a801300c43f0848b12fa042c1e9800900ee3b9c034902a80ef002401887e1022603b4240897d04ea09b401a80771dbe19ac2ba812303761a3c0dac66b09662a12091c66b290101de2ba894b00ee429439c8fc125e6364c0e987c280d309d4136885680131f2c3f0803112fa121c089800904ae048c0da80ed090215d403481b9129619b464081bb150906e66ed8ddd24de4b6c25781b78a0248d20dac481091600c477381b500d237ba0dac03108e6125424f80691be6379c2ae857b07c61ecc42c91c28247095c01887e102260024240848b12fa1f2c08583d300d20fec137827702463b9c42b8dac8247048c4a48dda824719ac38640598b7a11b402c812307ee201c0da85810cd6021a0dac5bd0b7e11b402c92570e6219c20d8ca890a222a0a0d6c1291001031e0fd8c952096031a0d5c17703d90646a148dd48317150c2a785d312a5032e2dc85bd07023ff43d58346803f16f44e1801f0eea15ac19d8011002652243b282b50b7216f44b080cb050e0d0446c818b032e0a3c64b418b8a9e0b6c14e40cba87e0ad41a383450f563f4447581d90c424f8434082db27b1007e0c88185291216f40c58765204a465c4718775210e004415a828b07e6032c1ee801f269e2b044df902a8323061481e868c830b181437783f70309062e3b29064830b05b40c0c92d0dbe1b940c087412446021a0c0d489056a1dd4008800f29121e742de85670dbe2584a1f8919106e17d423b864927c219b49d78a7e82db1d3c082c46d020904fe31f803e826b2d3c1448734825f01440904115852e003c53940ff86f22ca206ec05901ba174c48740dd80b2110c3bb876901fe110c06e81050322045208bc9cf00dd04560dd84450e8623b40f2915b02d9041602c949881bb016406e856f0c05037602c819101ba06e42c0809d07fa021496540dd8a8a243402680dc81ff15c432e40dfa33a06b48d540c789ee0a0c05081aa817b37d4710848b1c2102c647487fa812b46c486f852680ab097494d8337210e0cb4187805500a208341c18f7923923a3c25b9169038247f4281850d1d6203fc0b584b10e4202c4037809506a502c664c856b07e633141ee409587fa3f24150405580a208341c191c9017a311c94d405180aa02540288115022e083411992d70a86031c0ad80b0818f025408b8051046615142a192d7210e015408a80c701be06c40c08105056a0a74410883909fa109a06fc20d037e0454028908722564b5c8038117046615140b38095253601545b080c721c6037c1af82a1037612dc106916902ca16ac002886b05ca517c5b240df905a12cc03640c7812a059c94d811700a208cc2a285430a82401c96b908700aa045410685ef0d1207a41d081b10302041415a829d049620a422d40b1836e06d415a84c7016101560b38095253602548b48059012a0df415a84b903761a3404a818300a20454106828d0d92147402a85cf01be04d406340dfa2560a82063c1451df637647578f25105a0964175806f1be220343e490872256496c78d802f03f9025697a805182ce045408b820d00a24a6c04a84c71ce2410c0db83790ed20b2c855858723ae109a04ac0511ce2025408a805125360de48e0854505a10256028820d253606c40b282f12382150404a40518972014204ac58d04f5024e5ec83651795014608a8117096e45a40dd8051060608dc0c5815b018e01bc9fa80df025e29045eb8bb3015612c45f6869b281a17fc122874910261b24049886b012a2f8c41586eb0de21bcc5fa8bc90e160b6c5ba412f846e12dc8b4813f147204bc5d880ab09e64dbc05787230f1622941af86eb0eb61bc4379905117aa2f1c15e818522cd04fe105813f015613cc95887590f1504fe1058237022a045c8b48315027e0794435804f133e078c05584f30b921c8c3c58a3706be46220f1c20b015613cc2e4936f0e461e2c452835f0dd61d6c8288fcb120a2eba09fc15b022e12dc10685d10742147c0c282451776235423140df896e06ec03793f500a2056c0638303046e045408b916918022f7409f886b01be0e8412287088317078c0c581bb0d1a02ac77d41e383762f740dd84b7180212dc0dd81e327ea062c181823700a245a40ad80c7027e037e02881bb022a045c25b916910d617440c2910914ca037c46f892683c7062c2f181bb096e45a45408c3518c6299406f84e50c6a113c212840d1895062e18182370376045408b84b722d2062c11f82450e9221ac0f18c0105a604fe5f48a47027e2ee20f1c3030316091436481170e9202540448085012601440dd868d096e090417782d3048a) (ReplayFast.packedGroup 6 0x32b453f41f38b62065c1f987bc8197002c1b486568133002c065865680f716c42d3836d0b7a1b9c1a387ab003e16543108b891ffa25841d8906503e60fdc03d8fff0286026203dc4bb078201ea00fc6e7003d0db637383f707e616f40f991bd097616f41a387ab0b2a18847fe876f0ee90da62de912a8133108c1e5809912d61364337431b863600fa14bc207052d033e32180ce849711b4125421188da08420f1c46d03c50b3623682cc833f11b40cf411788da045a0dac46d03690be623682f881c311b4070414b88da052a06ec46d01b90d86236836e84a711b4129435b88da256a1acc46d128501ee236807a818b11b4062435588da24ba1a9c46d10e906ce23681b2842711b410942d788da0b5a138c46d04e10d2e23685d4813b11b404e434988da307219cc46d06710d062368a2e867f11b437e433b88da1ba2081c46d0205098e2368262866b11b428d433188da272a194c46d12d90c9e2368998803711b400d432588da5002191c46d26a10c7e2368ba8863b11b4535431788da248218ac46d123d08862368220862311b4501430788da28da181c46d148d0c062368a3885ff11b451a42f188da28f2177c46d14810b9e23689fa85cb11b450b42e388da289a16dc46d14490b562368a3085a711b452a42d188da29e2165c46d14dd0b0e2368a5c856311b4521429d88da281a14bc46d14210a3e23689fe851b11b452b428b88da296a144c46d14bd0a0e2368a7a848b11b451f423d88da296210dc67f0fc907d6784825f1b8d07a610d8a6503e9076e25f8a98830b091483a416385da011c11e4017850604dc143879d0016061400b904303b60a242de804903761e74005872f0aca0fdc2d8889f204a058c32c8fed03d2188445b40178582002c00b82898ec2408a00bc185076216f414381bb001617643ce872f0aca37a428080170dce12ec1a286590b620fcc9ab8680830b0614a4f4283804604da13bd1dd1e9909ce33f869b252106b61cd81ac84df398498e8ee484d33d247a587151e8509767208e5f05aa3932126c63f0a6615642f5412f919e1aba07dc03701f604bc982424b985229842278c30848b49647fb42418f3a22aa114c4b7043f002c8d0804883ef0fdc09b41e19b1216f422641b1836217343b341c187f604da0d7d1eb0dad04de00586568233002c8d0403388da00ca08ac26b0229041e25c811c815b002c30840a78de60782038c60f020a17ec038801907fa01fc11a40718e4a1cc402c85651066073a010ce0d1dd600bc08c4019a5960ff2005c00b0c122542005c609234618248a980210bee181430083b502da002c25b84b9096247eca0a808507fa43042c7855500320b0c91e841b081a100c03880ad173a05b415893ff04e63d5200cd1fb0c1218140b688bf026e4b0c16d81b7129a3f1c35f80ad0031002e30491e9004217dc300816d000a0ff42c78057020e029c00541199dda3bdc4bf8eea80431824a4c401987220ecc783400f82da09ea005c5bd0016107400c83fc801718240b685bd04f617dc3028601076a526411a83fd001e163c2aa802102323574a45800b1f721aca08cc39504e6160ca0081ae804317dc30085bd02da09ec304949907fa163c2aa8235001e10849618605038228741c68021081a503c8f8402182da008477a8b3d0c0a0ed4493410787e6155408c810680331804304822f09760f9425283f3132e05b400286090bee181430083b503ee08fca45816d0032052c7758ef308fe2c944038efa83ef1dec002858f0aaa015c26d8c8b23823ee43598d5d06c207da108ca4313ce2e1a040c081007d082e10587b310b222f48338f2324263d22105c20b20ce216c3db82111d56484c7514211a6124cb4790420b9e464c24756413b897200fc35d8f171e1e15ec09d83fd009209b412b8ea1008e38441058aed1e32167c31f859d117a3b143d983e10856287c040420b8f460ff209dc65702da3bac010811d0276394a040c08104c504ee1fe84b90422012403f84af021604ec14f8f0f1e2e012412b803f041647a478c420b85ce0bb476d8473214a40aa09dcf0f1e2e0ff425c8211009200fc105804904ae04ec31f87a31e3104ee5c38b370efe04ec78c936105d60b9a108c4b907fa07bc750420ba36600849bc41fd8132105209ac229045608fc09a41f78ef239420fac11d0942393a0f8ce611b524f5472941ed871e000a038c05100e106061b880be81d3153c20783a8804703a40c085bd07e607b45d583f700b21b742c98023050a10a434690830a0e2d9c4ab40238dba1a3436e80e9030201641fb83fb03da0fcc5d592290ace07c413782770452008c2a7866d14a206ec6a3811d079d008e33686690a9e172c217802303ea03e4214908327b107d68688c40833f067c9ff4117a6a24d34229811683e31ef40fc41ed8dba1a340f6818101d216f428382f883db0fdc0c080590851060613486dd0b4e06040e7877f06d219442fb85468303169c1fb83fb0dba07b42a7866d0302181c4ba854683030fdc0c041ed8ace1a043dc4109821232e2074c0e922e20fcc8b486dd0ace1a3c8f584bb0cd64cd417f41e9a0ba40aa0f1c26307e62eaa0e9c5850b7a17bc459805283871fac0fa41bf82da01320dcc453007d04ee10887a70fde33bc822911f02762d3206dc20901b506de02890be8073168c0288038836b)) (q (ReplayFast.packedGroup 6 0xd4417089e9053608bc46d81a0819f094c9298f4881871e1c34d8893032a10c4a3e888b0c6e2392041c7870de213c438f88fd11ee23a43c086370d8d01e603c8bd90106096c180408380f22f641808bd1007e114c5eb84a9180e2f4c5ea808300de1e3c34d80c3096e142c5588bdd0de213b40ca80ab0862512a061caf500f200fc5ec830108a62f5c25b8bd100f200fc5ec830108a62f5c2548bd3180e2f5422f84ef010601bc0bb81fb0d362ac46a8812b11260b7444a875d0fda1fc4069814e810701e45ec8301007e114c25a8bd680f301e455883010232040410f8b4716da0d1c88a4079896e2f5c01f8301089e114c5ec809917a101de58082a509163fda00bc4b9095e006400a835f001e1e6c03c83a7070e005c1bd8385007e0d24455809f019e030c27280770dce020a067c32905de0bc4183824519a61be422f90b10ea1030e1a4821306be028406184a117da2ae446380d902560e640ba80d30fe5030e050845301b62aec5f78177087e458a04fcb8501860b8a041c00f0f361d143fc827880f300fc03c85bf001e020c25c81bb002a0d7c03b824f01ee033c04f830881ef2d6c06740778032003c3cd84e50e8a097437f80770691027e229833080f300fc25c81bb023a006400a835f001e1e6c0808263066a0d24455809f0542013c03c830f019e01de1668076819f047400c830905ae07cc22984a0813f040425c84af0b261b5437383f703c60d6c8158b6b2642435c41a8b5a81032efc5fa82b717d900560dd800f03ee12d425c84af039e26343a6811d0e3a1bec08d83ef082e0f5c01f895304c5003e01181bb020e003c343809f046612e4067872903ee00f412b80810f361aec38780f71066170c00a8e5f1cc2093401f4015802a06ec59b83290372128207bc6e106c5033e00781f7007a1a1c04f8233002a070c342879b04fe190c3a584090e0212bc56e83ef019e091c2e0810905f1003e1328687013e08cc04081c30d0a1e6c36985f901ee1d2c220800e81ef1b843438081013e08cc1fe8d7501ed09fe0dd810684cb1cfc0e18428813f1a1434386d304ca027c314809c84cb070c01d8428810302040aa83f9038606ec25784b915ba047404340818d0e1a143148681096a020212dc451007d070e3438685038618a4340850705f1036e55b824517ee043c22980a10f2a036a0e1c72702a9005634286870d02070c00a40958f2202520b1c25b02c5029e1b580a684bb002c23d41cf83ee192a019c0330bb1062e2a1818a80b301640e7425582da24fa129c16d1e31093e0058ca2847b002ca22423982da199a110c00b1219086e00589608423002c4c94205801641920fbc4b5003107ae254801883bb173c12a41bd810a0d720dac30f0c8d06ce00c89be832b1e1c0de418b8a9e1ef209ac3f7061e014401184b7264205ac16b8b91007e035c05e410385e640aa070c3330269030e2298b868037006c290829704a502ee25b8018813b0274005803f04c612d425484b700de030c8be87d901760376037830305e20c0417380ab0d4d030e005803f04c602743bf84b524ae06d425b84a9121a04141ca811d00d223ec27d846f01860c0c19481228187246c10880a108a22bda04ec03f001605b4131850b114612d425484b700de1f6404e80bb88a22acc5e88b7717bd027619280e08123002c0da8018809b002c02640718a12047202bc56d00e2012a026c0bb1325007635a8013003a08cc12387be806705b4026891c803300fc3bf82050096002c942801907e60fec1dd83e9222e037418e825703663c946ec8f2f0166388200cc77f00662cec3bf8205020a00cc00c805707ca012c005890d205642dc009932280af1dfc102810500660064025800b16920a8459d8a09205500ce2b8877f040a012c082800b02da18448a180570ba609ec1fa803301ba2d7c8158103012219fc18e84af027611cc245825c80af0414061805704da0ff202bc77f040a012c082800b250a0fd402b8a09032a4f3c81592c50139030e3bf800b040a4e9c8a1804b020a4a140b680dd07ca07dc52283f503ba07ac2fe818b0976323c23980c2831705b4961945881bb03740c58352840b04140b6804d0c16088410d82050142386c7088487090a11e46fa8e211c3225a40384205840a0bba110c20503762bf2102c1bb040a00fc1108453053908860dd800b15fd081610d816d009a04140dd84f52202386c0508221040a0a3c087811d1cb9088627a81ff02da0134082800b0bc612e4258822105860a34144887d0a4e0b4c452889708420ffc2069001047908863d0911284371dfc171877f00162e1c17b803e840b06ec0b685db1b09036e81781cd01b507de0058611274e2b5a063cc05134e26a457f80c71795012e005804a83e70c6c72f414b8f0e086a080c00b18d1032e1ce80af0fe1014e1fb83fb000a16f42d384b101960404005824f00a60fcc04c896104ca271c253410187ee0fec00284a907e6002c2d885a70132369c1d591bd171219dc38386210cb21eac20982050d56107c1a582210201032e1fb83fb000a12a41f9800b096216c42d385bd095e02640658da7237a2e2431086590f562db2065c03f0016093c832814a813304dc06580992911032e2de8380813304dc00591a1070202641f9827e813307dc01181f30a9e16c404c84b10c4a002c8d080cb0472) (q (ReplayFast.packedGroup 6 0x231446087b30f92233467f8c710112105ca538e148113386c5ce949a807700fc03d8105000218fc1f783f907ce0224045803b1c9e08746d48e5511e20b2424a88bd118611cc3d988d31c9a33fc3318e570d06105c49c403b820a000431f83ef07f2122401d8eed1b961b0412f814d0a66384c46280d712e500ee1fc8105000218fc2bd803b01b2374c36084170b3637346ce88bd085a44c201dc3f90aee00ec08280010052023412b825f04623bd414f84171c1a24ac777408d80520414000863f05d24254998408b9de6374478f8e5b04be0ba2044c03f020a000422e8483042a36a472a84170bbe395c22c8df480f70fbc7908c79020a0fe46ea803f00f609a420b8e1d01663caa03dc03f07f237541f78f21008a04140008c791c3a226405987af1e563b2420b85870e9a0c0a038c2ad01a5014e0028bcb060e114c5e44041800a066a018c2430aa9009e2728027096e01c2013c005007e067c59e82d680370a1497b400ba60610a2000c0010016375c00d816503dd006e0058dd707f2000470f8f19005e010477c8ead02ca0fec0248f4905424cb435d858b238a15d439c864d165606f2005c005000200c435d8053003647142ba800b04aa1a3439691eb1df200f46a38a87033e00fa005c0010036049c79f857500a600c435d80371e32002c9228ef90d1e1a3439c81bb036a04840ad8161040603e423c81dd0e663d1200dc0531dca00c435d80011c3e006c7a6858b1df2059c0b98f3f01ea009c067800b10b209ac075834505d63282013c027210e526465d8bff04ae0a7c1f7876b0326508c3e7405381f60002005c01b05423ab470f8f491e322bb40059342806301ec7a6803100363d2478c925310b61edc0298ef904be484c79180011c3e009c0ac85390a4a3ab442f88d315da00dc341848508fe1c3c7a28f3f01fa127c50492cf0a620d9c01f876b1a1e0edc0c78f0b01120c9c49b407b80363d240188f1900a63be412f80011c3e471414f876b0a5d014e0188f190002387c013803700363d240298f4d200e31ac12b932d1d59014e0188f19000205cc23f8f3e8063006c7a480531df2421c12a82570061014e00080fb000200e479f801b1e92097c2bb8e1f004e00dc772822701ea014c1f7811f007e1dac79180f908320fac0c48f2d011a10ac20b8ecb0d164bda029c01b1e92097c018cf4d0ab6387c013801b1e921dac1f7855f1e45006e1fb859300020fcc791801b04ae44aa000c001006208e47a4403180a600c43b58dd68063387c00080531bae00c403d826b15da3c6473091c310c61f54045808d1d96122c13b829f055a07b40ce8f0a811739840188f1900a6375c01480a5053e122c13b407b80622bb402985931e32375c75682a1268500c60008e6100a6375c0148d1f0472421c65d8f4904ae3ab4111804307de3c8c0188147029201ec01f8e1f0ed606249b9812f0866245404c808b01c9026601483eb021a03da03dc00104aa3d342418e608063000412a8f4d1cc200c42418f3e8063014c6eb83ef1e460f1400082391e92421c12b8cbb1d5a088c0218e610052496c3e088310d5e0bac01894bb0f66485c0988a75115e02e412a8f4d0ab6187430b80eb216a1af422e902d093609bc4488281042d00c607880ef1e7e40b4772400180a6375c77c800104be3d2401183f70491000677c8031293239840298dd7029a0002018ce6100a6375c77c814d053e01ec000c03110c61f2c3b5800080f701ec1fb8f4880f739840298dd7029a00a41f78f2324b61f043e287b30fa200fc67f8f2d082e387c3b58fdd1e89014e03d83f900a501ee0b583fb09723be4037858b010a4812029c04904ae3c6473083fb1e9209d41368ef91d5a0fd47918053101a2184018405382c637c477282eb205a120479f40319e323984018848b1e9a008c7a48aed07a9006e7a480451e32008c7a685630ed64c9a005c57d01a2035406b80270086088c68f8aed1e320f0c0ac88f522fe12443c7885910621abc11d81292402235c46e815f03ae0bd407992ac800b04dc08c90870036065c10d847700a612dc002800b13dd006e1fd8023020606e400d401f8e0e137c20b81328037001402984b700f60a1c00d8023061e16e42c9803f0132002c1b4801f07ee12c41af8429036636b448d810101ae0a2c14182cb04e60b42081c54f00f6014c04c800b07ee05740b481fd084501ee1fb805306d20fec4a680230016026403d9141138e40aa03dc21b00460da40e480530232040c4af4053823604642dc8005007e0264005807b07ee10a42728053032a07a2029c00b07ee10a41b4807b0392046c08c8053004616e42d880990f5213ec2548a1f029e04d49f1895d0da104d600581a1026a27620d0c119093234120a7c2c100a6001408d8394826b001408c81b111a20cea08dc00b00f616e484c814e80a7002c03d8053040a0782029c5b902320d1c1fb80530b72046c005829f013208a450f802313e5014e2dc811916d9001609b83f70016001409b807b026e00141438134800b04dc0e080050342014c0e981b7174d06e60058240835f16940d780152901068604c85b926bd040600d81a10c6613cc99981008343092c9e58270832b0cec54d844f03b5053e09b811b80a612ea084c57d0bad041e43788f2820330bc53e828881ef009c26140db9dd603661fc8dc481a7) (ReplayFast.packedGroup 6 0xa7c2b580ef00ca019a077c0e50ad603ac2ba85770aae003c05ec54d017a496478d8dd92386097c431810920b50396007829f01ca03bc08c856b238236a41d28e41008636a42ef83f703e103be14f80ef238a03e2077c0e5001e000414f830f0076004c07791c125ea056c0b080510a86455c3178077030903be000830f0076004c0a283e701ca394c72f8da904be03ba072c00f00020a7c86683f9261e0fd4009803f02ca12dc152821d01c903e6007829f0aea420ca4c80878d9e021a077c5df20b503ae0a2814d001e006c44080671b92122c3468dd880cf2204000829f261e004a018c05b02320fcc1d285df2806019a008d303235d003e14f80eb0dc2008c00786db0062410c88f91b503b215d498790a5045e00440778392806303ac14f80f916ce15d436d80230dc24c3c8ee823504f600449e881550b4a177401885a881f31b6c00780230dc20a7c98790a5071a00448ee8395030603be13d85751296350ca40870527a21692075c00111020a7c25c89010025039614280ee80ef0afc0ef4065810a427a009c5e300ee03e42f1842301ca01dc009848501d64c0c2f1829f16ce015c07d83f500c903962f180770026039402d803f000e494c42d87b700da2da412f86c1166103ae70d806d054e3c1a072cb0b00da3c2203bc0130bc60a7c815807701d603942458da90bc6271c01f81f30bbe10ac4c440e58bc640ac03b829f01d615347298dc9007e001c1578eeb0c7e053407240f9947601b601b806c8027178c07c8013006e00d4815945308460ff424f8d0e81f30a7c07c8efb2696001a07cc5e31c420a9c7868ff7053e01b481580f901d63762036d303241e01b207cc01b1cc6053407c410981420022075c3f5050a271a02bcd9d054e371a00dc05700362204214401b8a0e015c00d801516ce00fc14f8101163a0a1200dc5010a0e00fc02b829f0e821cec98194990202108c8158077003610f4381405995720b9c22980ce80af03ac0078059053e01341fa805681d704140dd81bf1b09035e0dd8302818f021ca2a9452816f04c416d845316f5022608f81230119013605b804d011102de00c877f02da4264296912f0a0e012c1ca8090809b001c082857104f600643bf83fd03d64d942c78421009a174c5a08467080602b42fe86fb0f3e278a044c105003200ac3bf83fd03d60134653402b8542001c13d802b173204cc01f8089000218fc78b8561018d0226003827b234600ae003827b026600fc01580890c7e02ce3bf800081130a7c0998f170efe02da015c773000f00fc0b68001000e00ac31f855901123724a4c8cbb07de0a7c6ce82a1034a04246e5859d118221fc6df88cd1b9a0ab429a84171b8e1c6c6e9408982da000401f802b0c7e001c0448257210e0abc03d408982da000401f863f026609ac0599499007e05b4000863f026609ac1f781091fce230446688c50f92500c2ac829f202217b429a853b0a7a1c3c112928101ae105c04484970e2a0ab476640d79e5e38541498ea481673a840968e108057001c0b68001007e375478b949919760a7c70e82a11d560fbc44c80431e42526c3d780b30f8a3b2479587d1055a105c8478f0903463d0a003c16d000200fc2b080070056035c6ea88f510b203ac063826b022a04ca06bc03f02da000431f813304d600fc31f8149059e37fc06b807a805705b40008561007e0a7c05b813304d6031c01581499b72466c6ce402b80561e140a3c53712f5031e6ea8e1d10ce3aaa05bc0010ac200fc31f81911c3a22644388936800f05b4000803f04ae0a84063906710b2218c07587d5016e18fc0c88115053e3874003908f028a064c087811d03e5045608a816d007e3ec4000863f1fbe26448ee81f305d633047a540b784ae031c05b814923ba051a0a4c0c7016e05b4000906710ba233414f85350e1e4a040a3cdd9120601ea063c02f0056367205bc16d0002419c42e88cd00f602dc14f853512de1c5c61382ad0b0502de0b6848500f619ec15083d304ae3f7c116822f00262e7421185451ede40aa03ac02300ea140439987410e7a031c0d7843d016d031e03a800f23d6140439987410aea06bc11a843d25cd01d6007830b0a021c9c3a0873d018e15d49878035207e1a3c15a80750cda4bdc29582910565031e20b83fc800b0014063409f800a027a09bc00503c504d60028984822f001408b40ed800a03b2099c0051699024e0028092826300145c3412f800a0d82093c005033104860028358823f001459b411b800a1f6208cc00503cd04360028348820f001462b4103800a0a52080c00504c503f6002833481f300140b740f7800a4d8207ac00505f503ce002934c81e3001418f40ef800a0c72072c005062103660028afe81ab00145e040d3800a2f2a068c0051769033e0028aba817300145f74099800a2ff2046c0051809022e0028bf680f7001415840458c7e000201dc07b007e041400083f90076376477d825f07de3c940229203118a1f247108903293500ee00283f9007e01ec08280010c7e0f9c1f7803b01f6022c6e58e1301ae0ac2045c3f9007e0414000863f078a15ec04580d91b3a370c36086630b3622f4460833d119a36fc68d85871b8d022e1fc803f020a000431f808b1c1a425408384591d823bbc2c384171dd213a477a408b808a0fe401f8105000218fc12f82c9117a)))) (q (q (ReplayFast.packedGroup 6 0x4340088c0108be1a6c3c7863f0c721b143da88ef17920ef48e68081038e0162008c4ef0d361e3c35d870f08621a34287947d1b2a044a000c0010022006c60384a9001e007425b8ab702ae2a1455a8c7b157d00765bb8af917e606ac5f540018036301c254800f0d7601e48be84b7023a1a3400786bb000200745fd8afb021e048a00ec7ad001e00745818bf30d36117c63e830f0145007635d81230156043c0618af88003003c0008abe803712a4007845117d22f7c00d84e50a1213ec57b8be10de205dc22f82dd096e2aca00dc4a908a22f7c47d84b700f22ddc55940118f4a12dc3cb839708a2003c0378011095218fc31c801b0d362ddc0078abf156619fc60387ff0de22ada00dc06f17e62ad467b80ab24f9004603784b70f2e003c2548011157e2acc33f8ab5180e1a6c4178ab6802301bc3cb898b109a23845bb800f17e62f7c60380ab28fa2faa000c6bb0e1e001c03480b30bc60004022803e8003047435d81230bc600046b180c5065202ac008801b09f2033477d4011823a1aec09185e3065202ac7a384fb0002358c00d8efb019a0604008401b861e49f2000c6bb0e1e001c034811d0246426483c8377003a1aec091832901560d7c379887909420c3c0008021004e0cac00d869d1aa602d2013c04906aa3762010c5e50bce0e6435d80ab021e13e4053893d12763d1c47f88f709f621244208ab7069a020c9cb86990d3a1a5c200401d955e043c579401ba6ea2ab2009c0cb114100461908ab6801f00f428384290432141c01e87d70a160274603811d001e12ac063400f8c1e05b4003813c8017004412b92cb07f2108c009801104ae012425c84b102ca4b2c1fc800b001e10a2005d02b0016514a009c01104ae012403983fb054228cc1fa922920b2013c03e82510a820072008c3f9004e108c01f80110026009c010801b00520fec519800702622b4c136808507ea3aac790802b20fe2a841a082eb08a20f7a015c0110026001c09880270002190401083f507f63c841368eab14662b4c04280f501e210ac82c83df02420bb4465401b804e0fec0088013000e04c40148fb314662b4c1fc801b04da01fc04283f50d7612d400a91b5007e04bc215922920b2103410580e7016e24c4017896319d60cfa014c3fb00260044013808507f24c3c0038131000200fc31f806d0a99009e00891e8803700fc003801b026100860038045026100463bf801300fe021451983f507f20fec02d803f0022036c136822b0276006c02080f321320404914818b1955006e0228f16802300fc3bf83f9002601fc0428a3307ea0fec136801b0022011470e401184da387414f80011bfe00442ae92fb117a20c40108e13196e058c07d8e0a80371dfc14f802f0036009c8bf897f00223aea013c02f04561dfc211829f00023bdc4b784a31d92170c156809b195603dc1e680f280371dfc022802f053e000416c8f211d56158483388590f6620c49848df108a20bac1768331284a0c8c7718ec900e20f32009c03f0092059496583f907f604cc000863f240a1532008c1470945003e03a868c8017134492e8d0f0a9e339a003c29f003600a4016800f000e059c0ad816116d22bac8e092f50a86505404b80770ba1001e008800f005a00a4005800716d1002e00d802900150046007829f003622040148001269605940088b68801f0a7c00d91c5005a22040148001001e0594009400f803600a408580e5001d002e440800a801f0c3c00d8029001e00dc14f803f005608b401390991ce20a8c08b402b910200a42144027803600dc14f822d005a00ac0148b671102003c2118027047e21da016c01b053e282a014d2fd003700a414f888100363bac9a580308037006c14f802d006a522426b4035803600a433a402d80362204014802d0b262dac009816d0001006e016801b053e012c016801b001e1a32016c29f293200b414f80290176477412b930f0aea00040a2803504d600ec02b8a3b0ac212440218e9f054e37fa01dc02d005202ec2ba8035001e4a3c0434035801e2da48418086805b0a7c0328881053e00b4018d489000d00b65b58029805200b40188023009900c60148571020a006414f80350076006c11080ad0ba6027401883f312a500ee2568cac806b00a40488029061e006484c8571053e12dc00d8211047a4a0a018c029009a00b60148571053e4c32014c001006a00c4033802d00760fd402b8063029a00a40508e1d1c1e15641f7803f147618fc47a815110c60dcc00440a180020fd402b8063054e3c242ac800100ae0fbc2c1905b147500b6000803500ce00c414f80a1005a0a9c5858d9d0af60fe465b8a3b007e18fc4bf8b8304ae24cca0f402d81420a7c7078f091b8e00b42bd83f914763ecc4bc8b8304ae1b044998f0c8143000403180a11e12156442282e88143018c0008b0b0ab204fc17440679ca20a9c6fa406380b62d8c0fa4031806a003c000829f219a0fcc1fb8cb71476158402b803b07aa218c3e5811907e6500c01f8031029a29a407182591bfd00ee70982a71dfd00d601d83f70076008c01a80e5053e32dc5a88b3f001e04640008067160201c4031406782320fcca01814d1079018e0a68e111db63a8416f80430f821f7403180a112f900ee01a80e5001e000418780f901d600ec1f380bc806b03bc14f90cd006a019c042823081df) (ReplayFast.packedGroup 6 0x24080801108a61144208840d0036226c44e88a1111e209c5fa89a11346040425784b901022fb455c832f0256224c100845f0ebe00841ed8bab1766241406582372612011c0bd817901ce21b4012800c803700240088453020210345fa83ff000201bc00b84af18022fb446a86788027004c000806f0972006a009c00900260434000806f0022114c03c810107fe10345fa80df002e300200dc01108a60024000806f0026128455c801b10964144427888f04c2214c0868079040e0e5c4d089a30202111c5d98619015e24142578bed0256449c27580a91b56075c189805f00ba39140b8905480370024009810d0022114c03c800100de46748b98c0106be0052009c009000201bc008845300f2081c00e801b09722ae400c84250a062fd421183d707b213940808447176618b425780c107de2fb4435844302561dc40c38053121605f4009401d80120004037801108a601e4080845107fe10345fa801d0e8e300446a86f1004e2ecc30c84b9157212bc5f6845f02561324275889b113a223c41382b700420f7c4824027801200442298101081a2fd4000806f003a1d1c60086f111aa0ffc5d5946b07b62fb422f84c91136223c25c802197da305455c401d801200442298101081a2fd403c8207013e06ec60088d50de2083a008c00100de0044181800f002d0046000806f096a000403784af0022091408082ef09e6103400e8021060e115c615818f021a11cc1af8377192a1c2c04f88a704fa17a440f82a88043004412282ef020210348c384f3003a0b54000806f03aa0b8c155810d03fe3254453904921ee12e4194401d80f2435c1af8365031e0c1a008c00100de12e400482ef09da1bc4000806f00b204e445488a5111e225c00884af05e20ebc15b890b021a0bfc07f8306802300241778059027222c442a88a5020210ac27686f1000201bc03c8965058a0b8c17282d706620c4c07082d5002212bc1784011912e414422f81cb099a0f7c0e682ba80130004001c4b500dd0006000800905e2000c00783030d7612dc17380ab0186091427d88fb01b90026254800380020bbc3c786bb00220914273800307a60f641eb800906061bc4055801d05e21a6c22f8431091a05fc444863f11de16ea00ec10107ca03a491481410962117402c848d1ac204e2004c3d707a60bbc273810100321aec004810d192605dc0ff88a9114a229c4438897209200741ff801b053e008462981a706be0ca425884cf05e20f4422f867b091900861ff862d192622a444384e7011e009c0ce8021091e1da422f844307ca0bc2013cc93114e4124452889703fe05dc273842b21de06a417381110962029417887cd08be219437b402183fe0d7c0ce85af0cf63592004c5050035000e000802101ae000c010800105de004412284e702021aec055812300a201640618139060a0bc445482ff07ca221c9a991bc8007009c1ff802103260004008824505de006418b83150f1e1aec0dd868d06061bc405580290c7e18e42f485e70bca00246ac8e2d0ffe4584001400982161d4c240906709c6218c44b8009114a04e2014c6f109ce3e4c0bf848111fe212427140278032108a010c00105de004412280190f1e1aec0868c93114a225c00e83ff084500760bb82ef09ce040480084cb05e211741f284b1237a016408b93ad05fd00460008101003210342118101081a032431682ef0d760f4c1ec83d7031a0a64270843b0a2a0434272845d0606324c05588a9110e1232000c6bb08a600040808011081a18b4064801d07a60f641eb818d0532138421d851509ca117401c8c01024602ac25084b1099e2fb4314848d00d6220c4a2888b073d007600c8101081a108a008c00108a60404008946b176618641ce8bf50f1e12c455c802103763004378801d139a2efc34e80b12739007600084530d76007403c802103763004055801109622ae408083e50d6e050c1d583c7061e0cac18680fd046e0184365881504cd008635d800108a6004400e807909622ae4080946b176602bc1f28bf5021a07ec0bb84a100421adc0a183ab078e0c3c195830d01fa08dc03081530fd2099a010c9cd035a2efa00ec00108a60404008946b17660f945fa801d021a13bc25883a7015e1aec55c811d094230dc3fb83431fae0b1c1af827d046e1b3200ec0010036081c22986bb00421d1c00084531572262c42688e10d760e9c61b8bf51802235437880ab02fe18fc93e40118002006c2288453000204045fa8bed0022081c35d801d16ee016422f8019053e008408684ef2002452448583ff121230045e4844706fe2ecc7eb9077061e2fe45a58825010a223c443941907b6110c22283d1069e2532010c3a717ea0834028860d27e2300446a8929015602fa00ec45f0d361aec44d889d1142223c413885509360adca0c810303a20f6c5fc8bab07be0aec5d9401b800e027a008c07908a600045f68bf500321e3c35d845f002219ec0558c010f4206ec2ec810d00a613bc28986130c3218e431d86d1176604dc7d340118002114c03c8bed0d362fd43c780110376300421880c328fa01642f4805517090046000845300f22fb434d8bf50f1e043427780111802006c00e890b0a26226c31d81c4803b114c0008bed17ea117c35d807900322f2446385e1006611d425d80230f063e9c2cc80fc803700042298bf517da)) (q (ReplayFast.packedGroup 5 0x14005800f0606006c196800705ce0b8c00a8377053a0c1c3798175029500460058005213200640088344803301bc0058019000a003c00d8337000e0b8c00a83388037002c84c8004803300141959098802f002ca398004802b51840024011896e0012005c005096e003c25480dc800b0034008803f0202005c00a800b01aa006400d80d90962001200dc0190016035400a86bb002201ec1048007026201540dd812726720232002c0b900f6064c64988a9111e0adc351808b07b610340c78bdb0a02001200cc00b01aa033c09480150d7600fc08b80110f220c143f3808d03760362005c0150d7600fc080807b0022006c067801d01b2047c64988a904c2054c0998019003e0f940a186b70316129c00589970b5a07e42db9357026a22da00fc01500361aec25d40198036007408f8011002a036464988a9110e13d435d8013002e00fc080801907a6124c247867b08ba0f4438c8406803b006c00880150d7600fc080807b0412001c098801d03760234279867f26de4ac4319809511521a542c980b9110e0f940a184a7001611744cb83d309190076187929b020d006e00a800702620044258801b01b20154028820d00f218349f8808d0b92034a00dc1930022005c01f810100f6006405c801b011610340c7918b0009006e00a869b0022324c452889720a222a444784f500f600fc2278101000e0ebc485900108be1d6c1ff89090936111c0e882b901a1005600b806f003601e428b801700de006c03c8c4d019e01ec1e6813300c2005404680110412035407681290c2a04e200dc01700de0054046807b002200fc2278101000e0e9c00d837101260d9425c80d908ae033c04588d50de248ec45488a5111e414444b84af017204ac15b845f0396224c8a780d5099244ec1ef875f02660bf448481cd057a034200dc06f002e005400f808c802f008400d801700dd006e008801d00f21e641af807b0036214ca2d401b800e04c4010838901b2006c0084021811a007403c835f003f3d64008401d800e04c403d801106ee0e141c18004803740dc6494013823a0222008c099001b00fc000c00100de004422980090202003422384af17662fb41ce8619002e002c600878900262efc00d8869003a24541ab801f08ba0f6c01185b31986110a00fcbbf17da18b448a835708ba0f6c22283fd03ca0f5c00f401d8022114c004800100de040400684af088e2ecc1ce8619002e30043c4801300362fb45df86a51122223c41387fb20ee1bcc13e870b1791006e5f68bbf0d4a2fd404086f10631004e004800100de003400b80130036241c4a594a280370cbc08083f3077d0036000806f0026) (q (ReplayFast.packedGroup 2 0x12dc0094001801a001400580d9001e023400084b511f201ba000c0050006001400a8005001e004400284b700021aec002800f0d1a002c0038a8502ae19fc27c81251f4213ec55b4015896e033a008c4b7157d002e00287a500de12a425b83a7001a046a003c007096a0012003c005001641e4008806f002e) (ReplayFast.packedGroup 0 0x7e000403c800511f612d400780090a12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32383 : (runProg 6 (evenMask 217) (s32383,get4 s32383 0) p32383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h70 h82 h88 h90 h100 h102 h104 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),Z4747,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,(R (R Z5583 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u102 Z2791 102),(R Z6920 u70 70),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u100 Z185 100),Z3691,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1037,Z4903,Z1037,Z1037⟩,⟨(R u42 Z2145 42),Z6016,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2979 42),Z7133,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5113 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R (R Z6368 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4312,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R (R Z5332 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z6659,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3262 127),Z7740,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z4781,Z810,Z810⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5726,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨Z1084,Z4939,Z1084,Z1084⟩,⟨(R u108 Z2219 108),(R Z6088 u70 70),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3035 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z3995 u26 26) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1413,Z5167,Z1413,Z1413⟩,⟨Z2454,(R (R Z6394 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3201,(R (R Z7536 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z690,(R (R Z4405 u26 26) u90 90),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5372,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6728 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u127 Z3294 127),(R Z7829 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z949,(R (R Z4822 u26 26) u90 90),Z949,Z949⟩,⟨Z2022,Z5828,Z2022,Z2022⟩,⟨Z2873,(R (R Z7054 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u79 Z335 79),Z3795,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1168,Z4980,Z1168,Z1168⟩,⟨Z2303,Z6156,Z2303,Z2303⟩,⟨Z3086,(R (R Z7399 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1442 u90 90),(R (R Z5208 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2525 113),Z6512,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3222,(R (R Z7556 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z722 u70 70),Z4468,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1659,(R (R Z5518 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2695,Z6790,Z2695,Z2695⟩,Z3351⟩⟩,⟨⟨⟨Z158,Z3639,Z158,Z158⟩,⟨(R (R Z991 u18 18) u24 24),Z4858,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u42 Z2087 42),Z5870,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u49 Z2920 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3847,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5059 u26 26) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2345,Z6304,Z2345,Z2345⟩,⟨(R u108 Z3113 108),(R (R Z7497 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4196,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1502,Z5264,Z1502,Z1502⟩,⟨(R u49 Z2547 49),Z6587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3242 63),Z7651,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),(R (R Z5561 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,Z6836,Z2750,Z2750⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4756,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5600,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2795 102),(R Z6945 u70 70),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨Z1052,Z4910,Z1052,Z1052⟩,⟨(R u42 Z2155 42),(R Z6031 u70 70),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3012 u106 106),Z7146,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨(R u102 Z2389 102),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3165 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4340,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1546,(R (R Z5338 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2633 113),Z6668,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3266 63),(R Z7753 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z902 82),Z4786,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z5731,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6980 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3760,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4950,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6100 u70 70),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3049 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4017,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1420 u26 26),Z5178,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2478,(R (R Z6399 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3210,(R (R Z7542 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z694,(R (R Z4411 u26 26) u90 90),Z694,Z694⟩,⟨(R Z1627 u24 24),Z5413,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2681 100),(R (R Z6734 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨(R u127 Z3298 127),Z7852,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z953,Z4827,Z953,Z953⟩,⟨(R Z2028 u104 104),Z5836,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2883 u24 24),Z7067,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),Z5001,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2316,(R (R Z6240 u24 24) u88 88),Z2316,Z2316⟩,⟨(R Z3094 u44 44),(R (R Z7408 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,⟨Z1447,(R (R Z5227 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3226,(R (R Z7564 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z730 15),Z4500,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5528 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2712 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3357⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3645,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z996 u18 18) u24 24),Z4880,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2122,Z5960,Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z7106,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3860,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1287 u81 81),(R (R Z5074 u26 26) u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2351,Z6336,Z2351,Z2351⟩,⟨Z3119,(R (R Z7501 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u108 Z610 108),Z4204,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1509,Z5288,Z1509,Z1509⟩,⟨(R u113 Z2570 113),Z6600,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3250 127),Z7684,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4708,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),(R (R Z5565 u26 26) u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2768,(R Z6863 u104 104),Z2768,Z2768⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4764,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),Z5648,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2801,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z213 1),Z3721,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,Z4919,Z1063,Z1063⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R (R Z6048 u24 24) u70 70) u88 88),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7157 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z3918 u26 26) u90 90),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1399,Z5136,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6378 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z669,Z4360,Z669,Z669⟩,⟨Z1550,Z5348,Z1550,Z1550⟩,⟨Z2645,Z6695,Z2645,Z2645⟩,⟨(R u63 Z3270 63),Z7765,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z4799 u26 26) u90 90),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1983,Z5749,Z1983,Z1983⟩,⟨(R u127 Z2852 127),(R Z7015 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1111,(R (R Z4968 u26 26) u90 90),Z1111,Z1111⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6116 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3057 127),Z7343,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4036,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1428,Z5186,Z1428,Z1428⟩,⟨(R Z2504 u104 104),Z6444,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3214,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z703,(R (R Z4416 u26 26) u90 90),Z703,Z703⟩,⟨Z1644,(R (R Z5420 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u100 Z2685 100),Z6744,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z966 u81 81),Z4838,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2040,Z5856,Z2040,Z2040⟩,⟨Z2896,(R (R Z7084 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨Z1248,Z5008,Z1248,Z1248⟩,⟨Z2326,Z6264,Z2326,Z2326⟩,⟨Z3099,Z7432,Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4136 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1478,(R (R Z5234 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u113 Z2535 113),Z6556,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3232 63),Z7622,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5534 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3375⟩⟩,⟨⟨⟨Z175,Z3663,Z175,Z175⟩,⟨Z1004,Z4891,Z1004,Z1004⟩,⟨(R Z2131 u106 106),Z5991,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),Z7112,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R (R Z5102 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2358,(R (R Z6354 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4240,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,Z5308,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6619,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3254 127),Z7696,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4724,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),(R (R Z5575 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u38 38),Z6880,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4771,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1956 102),Z5661,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1072 u81 81),Z4929,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2211 u44 44),(R Z6067 u70 70),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3023 63),Z7169,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z506 u90 90),Z3976,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1403,Z5145,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6390 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,(R (R Z7529 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z683,(R (R Z4380 u26 26) u90 90),Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5361,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,Z6712,Z2665,Z2665⟩,⟨(R u63 Z3274 63),(R Z7799 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R (R Z4815 u26 26) u90 90),Z922,Z922⟩,⟨Z2001,Z5824,Z2001,Z2001⟩,⟨Z2862,(R Z7026 u70 70),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),(R (R Z4975 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6140,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3068,Z7361,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),Z4064,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1438,Z5192,Z1438,Z1438⟩,⟨(R u49 Z2515 49),Z6472,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3218,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R Z718 u70 70),Z4448,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1654 u88 88),(R (R Z5430 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2690 100),(R (R Z6765 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3325⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨Z978,Z4854,Z978,Z978⟩,⟨(R (R Z2053 u36 36) u38 38),Z5865,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1273,Z5034,Z1273,Z1273⟩,⟨Z2330,Z6284,Z2330,Z2330⟩,⟨Z3108,(R (R Z7489 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z594,Z4172,Z594,Z594⟩,⟨Z1496,Z5246,Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6565,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),Z7642,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5539 u26 26) u90 90),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2739 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3684,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u82 Z1012 82),Z4899,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u42 Z2141 42),Z6000,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2961,Z7127,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5109 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u42 Z2367 42),(R (R Z6362 u24 24) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3140 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4264,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1529,(R (R Z5313 u26 26) u90 90),Z1529,Z1529⟩,⟨Z2594,(R Z6632 u104 104),Z2594,Z2594⟩,⟨(R u127 Z3258 127),Z7722,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4735,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5579 u26 26) u90 90),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2783,(R Z6895 u70 70),Z2783,Z2783⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4748,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,(R (R Z5584 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2792,(R Z6929 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R u100 Z186 100),Z3707,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1046,Z4904,Z1046,Z1046⟩,⟨(R u42 Z2146 42),Z6019,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z2987 u26 26),Z7136,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R (R Z5114 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u102 Z2383 102),(R (R Z6370 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4316 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1540,(R (R Z5335 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u113 Z2622 113),Z6660,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3263 127),(R Z7741 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3536,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4782,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z5728,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6971 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1085,Z4941,Z1085,Z1085⟩,⟨(R u108 Z2223 108),(R Z6091 u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3036 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z3996 u26 26) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1414,Z5168,Z1414,Z1414⟩,⟨(R Z2475 u44 44),(R (R Z6395 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3203,(R (R Z7537 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z691,(R (R Z4407 u26 26) u90 90),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5394,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2673 u36 36),(R Z6729 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u127 Z3295 127),(R Z7831 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z950,(R (R Z4823 u26 26) u90 90),Z950,Z950⟩,⟨(R Z2024 u104 104),Z5833,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2880,Z7057,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z340 79),Z3797,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1171,Z4983,Z1171,Z1171⟩,⟨Z2304,Z6163,Z2304,Z2304⟩,⟨Z3089,(R (R Z7400 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1443 u90 90),(R (R Z5222 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3223,(R (R Z7561 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z723 u70 70),Z4484,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5519 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z6793 u24 24) u88 88),Z2700,Z2700⟩,Z3352⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,⟨(R (R Z992 u18 18) u24 24),Z4877,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u42 Z2089 42),Z5871,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u49 Z2921 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3854,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5060,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2347,Z6312,Z2347,Z2347⟩,⟨(R u108 Z3114 108),(R (R Z7498 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z605,(R (R Z4197 u26 26) u90 90),Z605,Z605⟩,⟨Z1503,Z5265,Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z6588,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),(R Z7672 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4692,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),(R (R Z5562 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,Z6842,Z2753,Z2753⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4757,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z5604,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2796 102),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3716,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1053,Z4915,Z1053,Z1053⟩,⟨(R u42 Z2156 42),(R Z6040 u70 70),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3013 u90 90),(R Z7152 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨Z1392,Z5133,Z1392,Z1392⟩,⟨Z2390,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2390,Z2390⟩,⟨(R u127 Z3166 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1547 u90 90),(R (R Z5339 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2634 113),Z6669,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3267 63),Z7755,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z903 82),Z4788,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6995 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3761,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4952 u26 26) u90 90),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u108 Z2274 108),Z6108,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3050 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4020,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1425,Z5182,Z1425,Z1425⟩,⟨(R Z2479 u44 44),(R (R Z6400 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3211,(R (R Z7543 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z695,(R (R Z4412 u26 26) u90 90),Z695,Z695⟩,⟨Z1629,Z5415,Z1629,Z1629⟩,⟨Z2682,Z6737,Z2682,Z2682⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,Z4834,Z960,Z960⟩,⟨Z2029,Z5837,Z2029,Z2029⟩,⟨(R Z2884 u24 24),(R (R Z7068 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),Z5004,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2317,Z6246,Z2317,Z2317⟩,⟨(R Z3095 u44 44),(R (R Z7409 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,⟨Z1452,(R (R Z5231 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z6544 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3227,(R (R Z7565 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z731 15),Z4504,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5529 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3359⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3649,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z998 82),Z4881,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2125,Z5968,Z2125,Z2125⟩,⟨(R u113 Z2946 113),Z7107,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z3861,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1341,Z5083,Z1341,Z1341⟩,⟨Z2352,Z6348,Z2352,Z2352⟩,⟨Z3124,(R (R Z7502 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z611 108),Z4224,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,Z5289,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6604 u104 104),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3251 127),Z7686,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4712,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),(R (R Z5572 u26 26) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2774 u38 38),(R Z6868 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4765,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1905 102),Z5650,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,(R (R (R Z6950 u24 24) u70 70) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1064,Z4920,Z1064,Z1064⟩,⟨(R (R u42 Z2162 42) u44 44),(R Z6056 u70 70),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7159,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z480 u26 26),Z3926,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,Z5137,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6380 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3186,(R (R Z7525 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨(R Z1551 u90 90),Z5350,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2647,Z6696,Z2647,Z2647⟩,⟨(R u63 Z3271 63),Z7768,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4812,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1984,Z5751,Z1984,Z1984⟩,⟨Z2855,(R (R Z7018 u70 70) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z314 15),Z3765,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u82 Z1120 82),(R (R Z4971 u26 26) u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u108 Z2278 108),Z6120,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3061 127),Z7350,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4040,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1429,Z5187,Z1429,Z1429⟩,⟨(R u49 Z2509 49),Z6451,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z704,(R (R Z4420 u26 26) u90 90),Z704,Z704⟩,⟨Z1645,(R (R Z5427 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u100 Z2687 100),Z6746,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z967 u81 81),Z4848,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2050,Z5857,Z2050,Z2050⟩,⟨(R Z2906 u104 104),(R (R Z7085 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,⟨(R Z1256 u26 26),Z5009,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2327,(R Z6268 u104 104),Z2327,Z2327⟩,⟨(R u108 Z3100 108),Z7467,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4144,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1481,Z5235,Z1481,Z1481⟩,⟨(R u113 Z2537 113),Z6559,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),Z7633,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4632,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R (R Z5536 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3665,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1005,Z4894,Z1005,Z1005⟩,⟨(R Z2133 u106 106),Z5992,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),Z7114,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3866,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1349,(R (R Z5103 u26 26) u90 90),Z1349,Z1349⟩,⟨(R u42 Z2360 42),(R (R Z6356 u24 24) u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3128 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4244,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1520,Z5309,Z1520,Z1520⟩,⟨(R u113 Z2575 113),Z6623,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3255 127),Z7704,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4728,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5576 u26 26) u90 90),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2779 u38 38),Z6882,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4773,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1958 102),Z5662,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2823 63),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1074 u81 81),Z4933,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2212 u44 44),(R Z6079 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),Z7304,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z507 u106 106),Z3980,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1404,Z5146,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6391 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,(R (R Z7530 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z684,(R (R Z4392 u26 26) u90 90),Z684,Z684⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5362,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6715 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3291 127),Z7807,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3581,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z940,(R (R Z4818 u26 26) u90 90),Z940,Z940⟩,⟨Z2002,Z5825,Z2002,Z2002⟩,⟨Z2865,(R Z7033 u70 70),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),(R (R Z4976 u26 26) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6144 u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3071,Z7368,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4065 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1439,Z5195,Z1439,Z1439⟩,⟨(R u49 Z2518 49),Z6480,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3219,(R (R Z7553 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R Z719 u70 70),Z4452,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1655,(R (R Z5509 u26 26) u90 90),Z1655,Z1655⟩,⟨Z2691,Z6768,Z2691,Z2691⟩,Z3326⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z979,Z4855,Z979,Z979⟩,⟨(R (R Z2056 u36 36) u38 38),Z5867,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7089 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z377 u24 24),Z3830,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1274,Z5042,Z1274,Z1274⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨(R u108 Z3109 108),(R (R Z7491 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4176,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6568,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),(R Z7645 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4648,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5540 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6812,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3397⟩⟩,⟨⟨⟨Z181,Z3686,Z181,Z181⟩,⟨(R Z1021 u88 88),Z4900,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2142 42),(R Z6004 u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2965,Z7128,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R (R Z5110 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u102 Z2376 102),(R (R Z6363 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3151 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4296,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1530,Z5323,Z1530,Z1530⟩,⟨(R u49 Z2597 49),(R Z6640 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3259 127),Z7729,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4737 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5580 u26 26) u90 90),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u102 Z2787 102),(R Z6897 u70 70),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3467,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z765 15),Z4749,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),(R (R Z5585 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2793 102),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u100 Z187 100),Z3708,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1048,(R (R Z4907 u26 26) u90 90),Z1048,Z1048⟩,⟨(R u42 Z2153 42),Z6024,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2992,Z7139,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨Z2384,(R (R Z6371 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3163 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1541,(R (R Z5336 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u113 Z2624 113),Z6663,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3264,Z7747,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4784,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z5729,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6972 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1086,Z4948,Z1086,Z1086⟩,⟨(R u108 Z2224 108),(R Z6095 u70 70),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3037 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,⟨(R Z1415 u26 26),Z5169,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2476 u44 44),(R (R Z6396 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3208,(R (R Z7538 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z692,(R (R Z4408 u26 26) u90 90),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5408,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R Z6730 u70 70),Z2678,Z2678⟩,⟨(R u127 Z3296 127),Z7839,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z951,(R (R Z4824 u26 26) u90 90),Z951,Z951⟩,⟨(R Z2025 u104 104),Z5834,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2881 u24 24),Z7058,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1174,Z4987,Z1174,Z1174⟩,⟨Z2312,Z6168,Z2312,Z2312⟩,⟨(R Z3092 u44 44),(R (R Z7401 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,⟨(R Z1444 u90 90),(R (R Z5223 u26 26) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R Z7562 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),Z4492,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5520 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3353⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3642,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z993 u18 18) u24 24),Z4878,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2099,(R Z5955 u70 70),Z2099,Z2099⟩,⟨(R u49 Z2932 49),Z7097,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3858,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5062,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2348,Z6320,Z2348,Z2348⟩,⟨(R u108 Z3116 108),(R (R Z7499 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4199 u26 26) u90 90),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1504,Z5267,Z1504,Z1504⟩,⟨(R u113 Z2568 113),Z6595,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3248 127),Z7674,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4696,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),(R (R Z5563 u26 26) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2755,Z6847,Z2755,Z2755⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z4760,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1899 102),Z5630,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2798 102),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1057,Z4917,Z1057,Z1057⟩,⟨(R (R u42 Z2157 42) u44 44),(R (R (R Z6046 u24 24) u70 70) u88 88),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7154 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨(R u102 Z2394 102),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3175,(R (R Z7521 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4352,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1548 u90 90),Z5340,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3268 63),Z7756,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z4796,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1978,Z5747,Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z7000 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u82 Z1107 82),(R (R Z4966 u26 26) u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u108 Z2275 108),Z6112,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3051 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4028,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1426,Z5183,Z1426,Z1426⟩,⟨(R u108 Z2492 108),Z6412,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3212,(R (R Z7544 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z696,(R (R Z4413 u26 26) u90 90),Z696,Z696⟩,⟨(R Z1630 u24 24),(R (R Z5418 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2683 100),Z6738,(R u100 Z2683 100),(R u100 Z2683 100)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z964 u81 81),Z4836,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2038,Z5853,Z2038,Z2038⟩,⟨(R Z2885 u24 24),(R (R Z7082 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨(R Z1180 u88 88),Z5006,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2318,Z6256,Z2318,Z2318⟩,⟨(R Z3096 u44 44),(R (R Z7410 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z579,Z4112,Z579,Z579⟩,⟨Z1470,(R (R Z5232 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3228,(R (R Z7566 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z732 15),Z4512,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5530 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3372⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3651,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u82 Z999 82),Z4882,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2128,(R (R Z5974 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u113 Z2947 113),Z7108,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3862,Z406,Z406⟩,⟨Z1343,Z5084,Z1343,Z1343⟩,⟨(R u42 Z2354 42),(R (R Z6350 u24 24) u88 88),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3125 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z612,Z4232,Z612,Z612⟩,⟨Z1514,Z5290,Z1514,Z1514⟩,⟨(R u113 Z2572 113),Z6608,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3252 127),Z7691,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4716,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R (R Z5573 u26 26) u90 90),Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z6870,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z4767,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1923,Z5659,Z1923,Z1923⟩,⟨(R u63 Z2811 63),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1070 u81 81),Z4921,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2189,(R Z6063 u70 70),Z2189,Z2189⟩,⟨Z3018,Z7160,Z3018,Z3018⟩⟩,⟨⟨Z486,Z3950,Z486,Z486⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6386 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R (R Z7527 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z677,(R (R Z4372 u26 26) u90 90),Z677,Z677⟩,⟨(R Z1552 u90 90),Z5352,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2652,Z6697,Z2652,Z2652⟩,⟨(R u63 Z3272 63),Z7786,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3572,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z4813 u26 26) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1989,Z5752,Z1989,Z1989⟩,⟨Z2859,(R (R Z7021 u70 70) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z4973 u26 26) u90 90),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6132,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3062 127),Z7352,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4048,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1430,Z5189,Z1430,Z1430⟩,⟨(R u49 Z2510 49),Z6456,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z710,Z4424,Z710,Z710⟩,⟨Z1648,(R (R Z5428 u26 26) u90 90),Z1648,Z1648⟩,⟨Z2688,Z6747,Z2688,Z2688⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z969 u81 81),Z4851,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5860,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R (R Z7086 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z364,Z3826,Z364,Z364⟩,⟨(R Z1259 u26 26),Z5011,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,Z6272,Z2328,Z2328⟩,⟨(R u108 Z3105 108),(R Z7470 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4160,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1494,Z5243,Z1494,Z1494⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6563,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3234 63),Z7639,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4636,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5537 u26 26) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3668,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u82 Z1010 82),Z4895,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2134 u106 106),Z5995,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),Z7117,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5104 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u42 Z2361 42),(R (R Z6358 u24 24) u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3136 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4252,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1525 u26 26),Z5310,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6624,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3256 127),(R Z7714 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4733,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5577 u26 26) u90 90),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2781,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2781,Z2781⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z4776,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1967 102),Z5704,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2824 63),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3738,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1075 u81 81),Z4937,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2214 u44 44),(R Z6080 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3992,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1411,Z5147,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6392 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z688,(R (R Z4400 u26 26) u90 90),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5369,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u36 36),(R (R (R Z6717 u24 24) u70 70) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3292 127),(R Z7819 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3582,Z88,Z88⟩,⟨Z941,(R (R Z4820 u26 26) u90 90),Z941,Z941⟩,⟨Z2015,Z5826,Z2015,Z2015⟩,⟨Z2870,(R Z7035 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1155,(R (R Z4977 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨Z3073,(R Z7382 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4067 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1440,Z5197,Z1440,Z1440⟩,⟨(R u49 Z2519 49),Z6488,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3220,(R (R Z7554 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z720,Z4456,Z720,Z720⟩,⟨(R Z1656 u88 88),(R (R Z5510 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2692 100),Z6770,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3327⟩⟩,⟨⟨⟨Z146,Z3635,Z146,Z146⟩,⟨Z980,Z4856,Z980,Z980⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7091 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u24 24),Z3831,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1277,Z5052,Z1277,Z1277⟩,⟨Z2343,(R (R Z6294 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u108 Z3111 108),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4180,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1499,Z5256,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6571,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3240 63),Z7646,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R (R Z5541 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2744 113),Z6814,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3689,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1023,Z4901,Z1023,Z1023⟩,⟨(R u42 Z2143 42),Z6008,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2966,(R Z7130 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R (R Z5111 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2377,(R (R Z6364 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4300,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1534,(R (R Z5328 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u49 Z2598 49),(R Z6648 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3260 127),Z7737,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4738,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5581 u26 26) u90 90),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u102 Z2789 102),(R Z6900 u70 70),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R (R Z4754 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R (R Z5586 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2794,(R Z6934 u70 70),Z2794,Z2794⟩⟩,⟨⟨Z188,Z3710,Z188,Z188⟩,⟨Z1051,Z4909,Z1051,Z1051⟩,⟨(R u42 Z2154 42),Z6028,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3002,Z7144,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z5125,Z1389,Z1389⟩,⟨(R u102 Z2388 102),(R (R Z6372 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3164 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4324,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1542,(R (R Z5337 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3265 63),(R Z7748 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4785 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5730,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u127 Z2841 127),(R Z6979 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3759,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1096,Z4949,Z1096,Z1096⟩,⟨Z2241,(R Z6096 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4004,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1418 u26 26),Z5171,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2477 u44 44),(R (R Z6398 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3209,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z693,(R (R Z4409 u26 26) u90 90),Z693,Z693⟩,⟨Z1606,Z5412,Z1606,Z1606⟩,⟨(R u100 Z2679 100),Z6732,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨(R u127 Z3297 127),Z7840,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3604,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z952,(R (R Z4825 u26 26) u90 90),Z952,Z952⟩,⟨(R Z2027 u104 104),Z5835,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2882 u24 24),Z7062,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z4991,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2313,(R (R Z6238 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3093,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z567,Z4100,Z567,Z567⟩,⟨(R Z1446 u90 90),(R (R Z5224 u26 26) u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3225,(R (R Z7563 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z727 15),Z4496,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5521 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3355⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3644,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z995 u24 24),Z4879,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2121,(R Z5956 u70 70),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z7101,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3859,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5071,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2349 42),Z6328,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u108 Z3117 108),(R (R Z7500 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4200 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1508,Z5286,Z1508,Z1508⟩,⟨(R u113 Z2569 113),Z6597,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3249 127),Z7677,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4700,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),(R (R Z5564 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2764,Z6855,Z2764,Z2764⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4763,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),Z5640,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1058,Z4918,Z1058,Z1058⟩,⟨(R (R u42 Z2158 42) u44 44),(R (R (R Z6047 u24 24) u70 70) u88 88),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7156 u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z472 42),Z3886,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨(R Z2397 u106 106),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3177,(R (R Z7522 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4356,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1549 u90 90),Z5341,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2636 113),Z6691,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3269 63),Z7758,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z4797,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1980,Z5748,Z1980,Z1980⟩,⟨(R u127 Z2850 127),(R Z7008 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1109 82),(R (R Z4967 u26 26) u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6114 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3056 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4032,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1427,Z5184,Z1427,Z1427⟩,⟨(R u108 Z2493 108),(R Z6424 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3213,(R (R Z7545 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z697,(R (R Z4415 u26 26) u90 90),Z697,Z697⟩,⟨(R Z1631 u24 24),(R (R Z5419 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2684,Z6742,Z2684,Z2684⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z965 u81 81),Z4837,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2039,Z5855,Z2039,Z2039⟩,⟨Z2886,(R (R Z7083 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨Z1235,Z5007,Z1235,Z1235⟩,⟨Z2319,Z6260,Z2319,Z2319⟩,⟨(R Z3097 u44 44),Z7423,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4120,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1471,(R (R Z5233 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6555,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3229,(R Z7614 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z733 15),Z4524,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5531 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3661,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u82 Z1000 82),Z4890,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2130 u106 106),(R (R Z5976 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),(R Z7111 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5086,Z1344,Z1344⟩,⟨(R u42 Z2355 42),(R (R Z6352 u24 24) u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3126 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1515,Z5307,Z1515,Z1515⟩,⟨(R u113 Z2573 113),Z6616,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3253 127),Z7693,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4720,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5574 u26 26) u90 90),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2777 u38 38),Z6873,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R (R Z4770 u26 26) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1955 102),Z5660,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1071 u81 81),(R (R Z4923 u26 26) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2210 u44 44),(R Z6064 u70 70),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3019 63),Z7162,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z496,Z3970,Z496,Z496⟩,⟨Z1402,Z5144,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6388 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R (R Z7528 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z682,(R (R Z4376 u26 26) u90 90),Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5359,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6700,Z2658,Z2658⟩,⟨(R u63 Z3273 63),(R Z7797 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3575,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,(R (R Z4814 u26 26) u90 90),Z917,Z917⟩,⟨Z1990,Z5823,Z1990,Z1990⟩,⟨Z2860,(R Z7023 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1129,(R (R Z4974 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6136,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3063 127),Z7356,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4056,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1437,Z5191,Z1437,Z1437⟩,⟨(R u49 Z2514 49),(R Z6468 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3217,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3217,Z3217⟩⟩,⟨⟨Z716,Z4440,Z716,Z716⟩,⟨(R Z1653 u88 88),(R (R Z5429 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2689 100),Z6764,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,Z4853,Z970,Z970⟩,⟨(R (R Z2052 u36 36) u38 38),Z5864,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7087 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z366,Z3828,Z366,Z366⟩,⟨(R Z1260 u26 26),Z5030,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,Z6280,Z2329,Z2329⟩,⟨(R u108 Z3107 108),Z7488,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4168,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1495,Z5244,Z1495,Z1495⟩,⟨Z2541,Z6564,Z2541,Z2541⟩,⟨(R u63 Z3235 63),Z7641,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4640,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5538 u26 26) u90 90),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2738 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3392⟩⟩,⟨⟨⟨Z178,Z3680,Z178,Z178⟩,⟨(R u82 Z1011 82),Z4897,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2135,Z5999,Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z7124,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z5107 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2364,(R (R Z6360 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3138 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4260 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1528,Z5312,Z1528,Z1528⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6628,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3257 127),Z7719,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4734,Z758,Z758⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5578 u26 26) u90 90),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u102 Z2782 102),(R Z6891 u70 70),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4780,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5706,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2826 63),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3739,Z258,Z258⟩,⟨Z1076,(R (R Z4938 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u108 Z2217 108),(R Z6087 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3030 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z3993 u26 26) u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1412,Z5166,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6393 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,(R (R Z7533 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z689,(R (R Z4404 u26 26) u90 90),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5371,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6719 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3293 127),(R Z7822 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z948,(R (R Z4821 u26 26) u90 90),Z948,Z948⟩,⟨Z2019,Z5827,Z2019,Z2019⟩,⟨Z2871,(R Z7036 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1167,(R (R Z4978 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2300,Z6155,Z2300,Z2300⟩,⟨Z3080,Z7387,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4068 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1441 u90 90),Z5206,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2524 49),Z6492,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3221,(R (R Z7555 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R Z721 u70 70),Z4460,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1657 u88 88),(R (R Z5517 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2693 100),(R (R Z6779 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3328⟩⟩,⟨⟨⟨Z152,Z3637,Z152,Z152⟩,⟨Z990,Z4857,Z990,Z990⟩,⟨(R u42 Z2084 42),Z5869,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2912,(R (R Z7092 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z379 u24 24),Z3832,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1280,Z5055,Z1280,Z1280⟩,⟨Z2344,(R (R Z6296 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3112,(R (R Z7495 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z603,Z4188,Z603,Z603⟩,⟨Z1500,Z5260,Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),Z7648,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R (R Z5560 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),Z6829,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3690,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1025,Z4902,Z1025,Z1025⟩,⟨(R u42 Z2144 42),Z6015,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2977 42),Z7131,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5112 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2378,(R (R Z6366 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u127 Z3153 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4304,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1535,(R (R Z5329 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u49 Z2610 49),(R Z6652 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3261 127),Z7739,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4740,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5582 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2790,(R (R (R Z6918 u24 24) u70 70) u88 88),Z2790,Z2790⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32383 ok32383)
