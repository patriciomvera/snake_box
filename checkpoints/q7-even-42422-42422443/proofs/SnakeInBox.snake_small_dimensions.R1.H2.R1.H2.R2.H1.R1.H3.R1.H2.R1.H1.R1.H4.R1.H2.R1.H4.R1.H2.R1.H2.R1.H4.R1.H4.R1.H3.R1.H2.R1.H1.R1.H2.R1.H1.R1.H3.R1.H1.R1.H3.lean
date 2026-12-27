import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 4362346525) (lf 10469605404) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 1004423676739420234) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 107759119499332) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061833) (lf 9298167911833444024360) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233317385788735498) (lf 9395634188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17181819116)) (node (node (lf 5570256915) (lf 1008901984982138926) (lf 5570256915) (lf 5570256915)) (node (lf 12685041829) (lf 138553498501216) (lf 12685041829) (lf 12685041829)) (node (lf 133605092925651) (lf 103365099356196) (lf 133605092925651) (lf 133605092925651)) (lf 2072701)) (node (node (lf 1269787) (lf 981894675969933328) (lf 1269787) (lf 1269787)) (node (lf 136902151184553) (lf 9298122896727891165262) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725987057749) (lf 12616958000) (lf 68725987057749) (lf 68725987057749)) (lf 3326221))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 963856087936237596) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 8117197971152999383048) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 14764703824) (lf 1876133) (lf 1876133))) (node (node (lf 9597722763) (lf 117660831105040) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 12214435894) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458688525) (lf 111060070252556) (lf 51132458688525) (lf 51132458688525)) (lf 16980533461)) (node (node (lf 10537312403) (lf 123156241842252) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 7822320312737077985344) (lf 1499191) (lf 1499191)) (node (lf 1531274456545771540) (lf 846767993437683750) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 1056879)) (node (node (lf 33537050976269) (lf 7600761203478323494936) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 129755190755423) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218653) (lf 120952453726256) (lf 139103322218653) (lf 139103322218653)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 74773770403848) (lf 127008023109831) (lf 127008023109831)) (lf 1925227)) (node (node (lf 85771370446980) (lf 900809546141335580) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957943849737030778894) (lf 113262583201856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929432590) (lf 97866467393556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121147447)) (node (node (lf 5838675991) (lf 1008926174237950042) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 954873077803089992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 11140726822) (lf 118211661586583) (lf 118211661586583)) (lf 1958111)) (node (node (lf 121508719730829) (lf 117657945423896) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980123837) (lf 11006631972) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 7453367412465659838520) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 79187223900077411688054791) (lf 3285391) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26940786663461) (lf 8265006128515753967656) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 6789068428839538032652) (lf 57729259970569) (lf 57729259970569)) (lf 16980484331)) (node (node (lf 44533509398543) (lf 13423108168) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289668611578869858322) (lf 14630469708) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 747687705076613156) (lf 53331750395977) (lf 53331750395977)) (lf 13872528070710259417144)) (node (node (lf 10330320810210796666888) (lf 12214255632) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11511056563710617518104) (lf 981897974504865868) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9224371956933029675210) (lf 11409162282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249018049)) (node (node (lf 1319067) (lf 1116976278525280280) (lf 1319067) (lf 1319067)) (node (lf 96716463925156082222497824) (lf 11946156082) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942183) (lf 107764756545596) (lf 942183) (lf 942183)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 119857237147676) (lf 6509830169) (lf 6509830169)) (node (lf 46734412161093) (lf 14093639762) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 129755526299716) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 109962840309806) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398212802) (lf 97865930522636) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2097388)) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 1466517) (lf 8265069182209072152622) (lf 1466517) (lf 1466517)) (node (lf 120410953375891) (lf 108862657576996) (lf 120410953375891) (lf 120410953375891)) (lf 14020088513050138345532)) (node (node (lf 85232590957988797898440714) (lf 136347495530512) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 8265105231896812109908) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 107757508788272) (lf 68725987057693) (lf 68725987057693)) (lf 3490065))) (node (node (node (lf 1597587) (lf 3162451) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 7896134290838605381660) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 738665111048454152) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 14093713490) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 138551552344080) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981793255562) (lf 136351656640566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 120955675049996) (lf 44535388872717) (lf 44535388872717)) (lf 16980582613)) (node (node (lf 10537345173) (lf 138551552344140) (lf 10537345173) (lf 10537345173)) (node (lf 65424767508503) (lf 1008911876090331200) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330785941) (lf 6789203551122010554406) (lf 121510330785941) (lf 121510330785941)) (lf 974943)) (node (node (lf 85835946946058649289785356) (lf 6715371531134182948888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 882782499154460684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 990907372917112880) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 113260972589096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 7305793433487435923464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7181262891)) (node (node (lf 10470137988) (lf 1008913529384468508) (lf 10470137988) (lf 10470137988)) (node (lf 855780147877691534) (lf 123158187999296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532684431) (lf 828743702276407316) (lf 131405532684431) (lf 131405532684431)) (lf 16712130775)) (node (node (lf 10268893319) (lf 10200743952) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 8043708267617806041160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 828755793683021866) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067577)) (node (node (lf 8117414157133615939724) (lf 138548666662936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 532543) (lf 828753597277077542) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 909828285167910968) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061863) (lf 927833887450169384) (lf 31339370061863) (lf 31339370061863)) (node (lf 110514207752328) (lf 7231862344203410636812) (lf 110514207752328) (lf 110514207752328)) (lf 7449927759)) (node (node (lf 44533509398537) (lf 13825761358) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550856883) (lf 116562057658446) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 90165322580004) (lf 1728595) (lf 1728595)) (lf 8389615675)) (node (node (lf 10330428900450345582600) (lf 622608) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416639129) (lf 963886874261880908) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 97861903990832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 1826977) (lf 9150548914451132366872) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268019740704) (lf 909834883244310596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942115) (lf 8117477222917199183932) (lf 942115) (lf 942115)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 10805813401) (lf 9150404801462079504412) (lf 10805813401) (lf 10805813401)) (node (lf 97926681115943859833552900) (lf 14967079004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 120959567364166) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803497552822404) (lf 1597456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92919873962120) (lf 117659421818926) (lf 92919873962120) (lf 92919873962120)) (node (lf 8634058124478159274122) (lf 828739302619283468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023667)) (node (node (lf 46731190509587) (lf 963875884313002048) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416491669) (lf 9150449851752004452406) (lf 12416491669) (lf 12416491669)) (node (lf 8929206032956583854226) (lf 90166933454884) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17249050861)) (node (node (lf 14698127515) (lf 963886874261880848) (lf 14698127515) (lf 14698127515)) (node (lf 33539064422427) (lf 9298140915524447191126) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890978005) (lf 108857020432432) (lf 123709890978005) (lf 123709890978005)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 1315073083908046852) (lf 8043744272225569259548) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 98531217785703672605851654) (lf 765686706665242632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781959)) (node (node (lf 7453250302387237781643) (lf 864780748853870616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 12482871354) (lf 26941189349391) (lf 26941189349391)) (node (lf 59929625468997) (lf 747678905225494548) (lf 59929625468997) (lf 59929625468997)) (lf 2040021)) (node (node (lf 10537312389) (lf 1135020368882270286) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 8265069192104676802624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804037) (lf 7453313359374526644262) (lf 14832804037) (lf 14832804037)) (lf 2105583)) (node (node (lf 85837127663780156267462668) (lf 95667712540696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 1062926485121916940) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 103366038880306) (lf 794719) (lf 794719)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 136350717116456) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 891787498379329544) (lf 44535120453701) (lf 44535120453701)) (lf 15906726059)) (node (node (lf 5301739535) (lf 1134999476013858856) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 113263120072776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 107762072190996) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577781975)) (node (node (lf 14429642899) (lf 1008889885857349648) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 8265096218100487585864) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 7453313361573549899818) (lf 50033349713947) (lf 50033349713947)) (lf 8658034753)) (node (node (lf 270359) (lf 7896071238244798824472) (lf 270359) (lf 270359)) (node (lf 1581247) (lf 882798991828877354) (lf 1581247) (lf 1581247)) (node (lf 123709958095008) (lf 990893079265935416) (lf 123709958095008) (lf 123709958095008)) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 1116985074618302504) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 747674507178983436) (lf 1663051) (lf 1663051)) (lf 1958095)) (node (node (lf 82209907429036952849072140) (lf 14631067738) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16308986035) (lf 119860995244116) (lf 16308986035) (lf 16308986035)) (node (lf 63228026200147) (lf 6936804524210208047140) (lf 63228026200147) (lf 63228026200147)) (lf 16980599019)) (node (node (lf 101715094446217) (lf 14630469648) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297257) (lf 981902372551442508) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 909828284765110320) (lf 68725987057755) (lf 68725987057755)) (lf 3285391)) (node (node (lf 1826971) (lf 8043537106642709839900) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151776) (lf 13154115652) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 120958896275516) (lf 1990885) (lf 1990885)) (lf 3244349)))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 7896107269240841109532) (lf 15100813465) (lf 15100813465)) (node (lf 954873085387358340) (lf 15839518828) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941733) (lf 115462277578826) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 10939367440) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 846753701128798220) (lf 44535388921869) (lf 44535388921869)) (lf 16309182643)) (node (node (lf 10182981046450943836164) (lf 1008916278633300040) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548453) (lf 8265123229802647207990) (lf 1548453) (lf 1548453)) (node (lf 51132995624981) (lf 765703199339659302) (lf 51132995624981) (lf 51132995624981)) (lf 16980484285)) (node (node (lf 14698111115) (lf 1117015860944044048) (lf 14698111115) (lf 14698111115)) (node (lf 67623924949019) (lf 9150593986731289870426) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733455517) (lf 13556596784) (lf 121510733455517) (lf 121510733455517)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069256880132) (lf 9298140883638609985564) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 127007486189767) (lf 846751500763267080) (lf 127007486189767) (lf 127007486189767)) (lf 13282196222757368004680)) (node (node (lf 9887797112474236461066) (lf 10940022812) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 61026049810471) (lf 136351925076026) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 846758097833033748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135043461781422292)) (node (node (lf 7822122132367603810436) (lf 1008922877850550356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 9150548936441364922432) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 103365233573926) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056431)) (node (node (lf 121506572230797) (lf 109961363914776) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559227) (lf 1004410480049553444) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 11946229810) (lf 1843423) (lf 1843423)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 9150404808059149271080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 990866690986868744) (lf 44535120453641) (lf 44535120453641)) (lf 1941613)) (node (node (lf 11745222791) (lf 12483584058) (lf 11745222791) (lf 11745222791)) (node (lf 35737416572945) (lf 138551887888456) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 747687701318516772) (lf 44535523155985) (lf 44535523155985)) (lf 66528440295481)) (node (node (lf 1253401) (lf 927833887449874448) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 8265123239698251857992) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 103365502009386) (lf 121510733439179) (lf 121510733439179)) (lf 17249050849)) (node (node (lf 778267) (lf 7896107267041817853976) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 107758515421232) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 12348883000) (lf 843877) (lf 843877)) (lf 3227955))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 9150539916047970631720) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979607051) (lf 828739301008605196) (lf 58829979607051) (lf 58829979607051)) (lf 16040911055)) (node (node (lf 1812111379) (lf 16644595832) (lf 1812111379) (lf 1812111379)) (node (lf 12685090995) (lf 123159664394326) (lf 12685090995) (lf 12685090995)) (node (lf 102158438002440724053245970) (lf 8117396144929766834212) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315707)) (node (node (lf 828750302635278484) (lf 105558217064464) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 1117015860944044108) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605901) (lf 990893079265738800) (lf 68725718605901) (lf 68725718605901)) (lf 3424519)) (node (node (lf 8191210140627507527822) (lf 100066027552796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 13288333382) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 108864805060676) (lf 1990887) (lf 1990887)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 113260167282716) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 1062960569982378058) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 115461874925636) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728186064937) (lf 100067235512366) (lf 57728186064937) (lf 57728186064937)) (node (lf 129207314800843) (lf 990868890009862156) (lf 129207314800843) (lf 129207314800843)) (lf 1949932)) (node (node (lf 5570453523) (lf 1135014320159031342) (lf 5570453523) (lf 5570453523)) (node (lf 12685041813) (lf 138555109113976) (lf 12685041813) (lf 12685041813)) (node (lf 118211795902611) (lf 7453367401470543560740) (lf 118211795902611) (lf 118211795902611)) (lf 14020102025499227553884)) (node (node (lf 3959660571) (lf 113254932774928) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184537) (lf 8265123242996786741326) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555767837) (lf 990895278289027120) (lf 53332555767837) (lf 53332555767837)) (lf 3375377))) (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 981870486714155036) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 6125057697579801018376) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 852048) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403029131) (lf 119857706909712) (lf 10403029131) (lf 10403029131)) (node (lf 129205167022219) (lf 113261912113206) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 9395896332) (lf 59928551710733) (lf 59928551710733)) (lf 2072819)) (node (node (lf 117108525670547) (lf 123158389325900) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 7896107289032050409536) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531270608053633044) (lf 91264834207782) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1056863)) (node (node (lf 51129237020685) (lf 7895909108658213191704) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 9127583752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 6979977264) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 105564391079976) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 828737103596027912) (lf 118211393151111) (lf 118211393151111)) (lf 7315742795)) (node (node (lf 9463480452) (lf 927831143905607708) (lf 9463480452) (lf 9463480452)) (node (lf 96218744414351) (lf 116561118134336) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 6936804515414115024916) (lf 131405532717255) (lf 131405532717255)) (lf 7986667575)) (node (node (lf 5838659603) (lf 1008926176385433690) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 981894675969966152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 91266445082662) (lf 135804116066455) (lf 135804116066455)) (lf 1958079)) (node (node (lf 6936696433977169445004) (lf 119856968712216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472861) (lf 14966620196) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450695248) (lf 882806687403638840) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3260715))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 9150449844055423057960) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 666609716033650700) (lf 57729796874249) (lf 57729796874249)) (lf 16980484325)) (node (node (lf 26939175837705) (lf 13423370312) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920815357227327522) (lf 15033172044) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535388905489) (lf 93469494558756) (lf 44535388905489) (lf 44535388905489)) (lf 140754200477880)) (node (node (lf 10330428900450345598996) (lf 12482723856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511308765289750265880) (lf 1008919572671742028) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8191345281055680184474) (lf 115460130095146) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105569)) (node (node (lf 1319063) (lf 7896134288639582126104) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241712) (lf 14966734898) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 843843) (lf 8117450201319434911804) (lf 843843) (lf 843843)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 123155772080156) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115943860034904130) (lf 14966997074) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 111063962566726) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111941) (lf 89620666875920) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 11677564974) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982089117834) (lf 6936804511016068513804) (lf 981897982089117834) (lf 981897982089117834)) (lf 1990771)) (node (node (lf 14161436819) (lf 864793393975787578) (lf 14161436819) (lf 14161436819)) (node (lf 12685090981) (lf 8265123225404600696878) (lf 12685090981) (lf 12685090981)) (node (lf 8929206034056162730178) (lf 909817290051633188) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 14020102025498287898684)) (node (node (lf 10537361555) (lf 981897974504865808) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 8265123246295321624660) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 13153894448) (lf 68725718556749) (lf 68725718556749)) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 8043708243428550230044) (lf 1400995) (lf 1400995)) (node (lf 47833655336967) (lf 738665112659066888) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 129756465823826) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 10939990040) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 138550679928886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625501773) (lf 9396092940) (lf 59929625501773) (lf 59929625501773)) (lf 2072825)) (node (node (lf 10268876933) (lf 954876381639639118) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 1116998268757835840) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 6936777503711955402790) (lf 14295916741) (lf 14295916741)) (lf 115457138689183988937637950)) (node (node (lf 85837127537679366701088780) (lf 7084306412609045069848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 76972189941772) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 14764703792) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 882780299124572168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040960235)) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 136352327729216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978770998051014) (lf 846758099175309332) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130743)) (node (node (lf 12282175639) (lf 864774695634010128) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 9298086864632337252424) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 846770192460939306) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067553)) (node (node (lf 8117414155484147122316) (lf 7084369463003828371480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516155) (lf 882796792805621798) (lf 516155) (lf 516155)) (node (lf 12987084341976450596896) (lf 111063023042616) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 963862685006004264) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514207752328) (lf 7453223273088327909388) (lf 110514207752328) (lf 110514207752328)) (lf 7449731119)) (node (node (lf 44533509529617) (lf 13826023502) (lf 44533509529617) (lf 44533509529617)) (node (lf 12282388627) (lf 123159127523406) (lf 12282388627) (lf 12282388627)) (node (lf 50033618231379) (lf 11006246948) (lf 50033618231379) (lf 50033618231379)) (lf 8255332443)) (node (node (lf 84122774184073) (lf 13825064976) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 981901273039798348) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 11945787440) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 1269911) (lf 8265123213309972791320) (lf 1269911) (lf 1269911)) (node (lf 869299194305118368) (lf 1004413780731969604) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106994141370981130044981282) (lf 12617121852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326265)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 7600923335263932383260) (lf 12953329821) (lf 12953329821)) (node (lf 117111478853765) (lf 852063) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 13288407110) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812293645844612) (lf 102265520603152) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 828755251310133384) (lf 119858445107246) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921925) (lf 101164465455116) (lf 44535388921925) (lf 44535388921925)) (lf 2056435)) (node (node (lf 46731190542357) (lf 1116998271643877440) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515685) (lf 7896134305132256542774) (lf 1515685) (lf 1515685)) (node (lf 8929206034056095482002) (lf 115459727441956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249050845)) (node (node (lf 12550627475) (lf 981901273039798288) (lf 12550627475) (lf 12550627475)) (node (lf 67624059232299) (lf 9150593984532266614870) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218715) (lf 13288128560) (lf 139103322218715) (lf 139103322218715)) (lf 3326229))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069458231330) (lf 8265105201110486532124) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 98531217821732469624815622) (lf 6567806576947399835656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781927)) (node (node (lf 1155085) (lf 927831143637172248) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 113262180548666) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 6789149498030877360148) (lf 51132458639373) (lf 51132458639373)) (lf 2072805)) (node (node (lf 117108525670533) (lf 963886879429279828) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 9150539929242110165056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 828753596270444582) (lf 121510330671253) (lf 121510330671253)) (lf 2105567)) (node (node (lf 85837127663781805736230924) (lf 100065759117336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 9932890132) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 107764085456946) (lf 778331) (lf 778331)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 138549740404776) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 108860778528776) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819)) (node (node (lf 5301985295) (lf 11678277678) (lf 5301985295) (lf 5301985295)) (node (lf 35737416622121) (lf 117661166649416) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092016033906830) (lf 9932767252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781943)) (node (node (lf 12282159239) (lf 10469212176) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 9298113886230101524552) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626072629275) (lf 828755795293700138) (lf 67626072629275) (lf 67626072629275)) (lf 8657838145)) (node (node (lf 778273) (lf 8265006119719660945432) (lf 778273) (lf 778273)) (node (lf 1564859) (lf 14966669354) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 101162049732664) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 1134999473396219944) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 6936723446222775697420) (lf 50033081294923) (lf 50033081294923)) (lf 1958063)) (node (node (lf 82209907429036952849072136) (lf 15033720928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213631667) (lf 123159530176596) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033483997203) (lf 7453313358275015016484) (lf 50033483997203) (lf 50033483997203)) (lf 16980599003)) (node (node (lf 101715631349897) (lf 15033171984) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297241) (lf 1008923970718318668) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555816989) (lf 101160438923312) (lf 53332555816989) (lf 53332555816989)) (lf 3318163)) (node (node (lf 1237135) (lf 8264898035527627112476) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 14966882372) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 12617318460) (lf 1876163) (lf 1876163)) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 8043681221830785957916) (lf 15101075617) (lf 15101075617)) (node (lf 1026930679425286276) (lf 1062970465587028060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 120959835799626) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 113260637044752) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783047434250) (lf 102266795671606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132458688581) (lf 103363488743436) (lf 51132458688581) (lf 51132458688581)) (lf 16980582643)) (node (node (lf 86321931657363) (lf 1135017068199903304) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548437) (lf 8265105217603160948794) (lf 1548437) (lf 1548437)) (node (lf 46734814781461) (lf 93469628776486) (lf 46734814781461) (lf 46734814781461)) (lf 16980353213)) (node (node (lf 14698373275) (lf 85772107743256) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9298167939321234718810) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 990902974870536240) (lf 139103053766813) (lf 139103053766813)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 11342749829) (lf 9298167905236374257692) (lf 11342749829) (lf 11342749829)) (node (lf 113812943986823) (lf 74772159791112) (lf 113812943986823) (lf 113812943986823)) (lf 13282128667113555558440)) (node (node (lf 9887797112474035109892) (lf 10469531676) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 61026049810447) (lf 138550948364346) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523139655) (lf 81369229557780) (lf 44535523139655) (lf 44535523139655)) (lf 2023543)) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8265123235300205346880) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 882796791798988838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056415)) (node (node (lf 88521223348365) (lf 10201169944) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 1004413778584485924) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 7305757431078695960632) (lf 1827035) (lf 1827035)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 864783492532666408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 74773770665992) (lf 57729259986953) (lf 57729259986953)) (lf 13429788191944845590604)) (node (node (lf 13892706439) (lf 13087752250) (lf 13892706439) (lf 13892706439)) (node (lf 1369129474381430824) (lf 13825065036) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750412361) (lf 6789149506826970382372) (lf 53331750412361) (lf 53331750412361)) (lf 70926621024313)) (node (node (lf 13745439023113) (lf 981877083783626768) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023593) (lf 9298140907827865796680) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 107763548586026) (lf 138003542139083) (lf 138003542139083)) (lf 17249050817)) (node (node (lf 188431) (lf 927825091357147160) (lf 188431) (lf 188431)) (node (lf 35738222010417) (lf 6375997488) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 129754720993336) (lf 876645) (lf 876645)) (lf 3277107))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 9298113868637915480104) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 846753699786522636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911023)) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 12416606373) (lf 123159932829786) (lf 12416606373) (lf 12416606373)) (node (lf 102158438020455122562727954) (lf 828752498369429540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203)) (node (node (lf 828746454143238280) (lf 927847081589604368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 1135030259721961548) (lf 12416524441) (lf 12416524441)) (node (lf 51133398229021) (lf 101162049536048) (lf 51133398229021) (lf 51133398229021)) (lf 3293449)) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 14966898758) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 891820485338775620) (lf 1892547) (lf 1892547)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 116558702215196) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 778320) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 120959433146436) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 102266258800686) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439435) (lf 1062926485121531916) (lf 120410416439435) (lf 120410416439435)) (lf 17181819116)) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 1548467) (lf 8043681231726390607918) (lf 1548467) (lf 1548467)) (node (lf 120410819158163) (lf 882795692287361060) (lf 120410819158163) (lf 120410819158163)) (lf 14020102025499227422780)) (node (node (lf 6107144219) (lf 116553870311440) (lf 6107144219) (lf 6107144219)) (node (lf 136901614182553) (lf 9298140911126400680014) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725987057741) (lf 103361072824368) (lf 68725987057741) (lf 68725987057741)) (lf 3440913))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 1008892084881031196) (lf 417827) (lf 417827)) (node (lf 56630151028807) (lf 738665108900970504) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449944167) (lf 15838576720) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 123156241842192) (lf 11476770955) (lf 11476770955)) (node (lf 837765199679471754) (lf 116560447045686) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 990868890010124300) (lf 51132727140421) (lf 51132727140421)) (lf 1990869)) (node (node (lf 14295408787) (lf 136352529055820) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796951) (lf 8043681241621995257920) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785989) (lf 11140464678) (lf 121510330785989) (lf 121510330785989)) (lf 1007735)) (node (node (lf 51131384569877) (lf 9150287705672744402968) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 1004392886252634124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 129749620490288) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 109962437656616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486466157489772093634) (lf 101164197019656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7449960523)) (node (node (lf 10470137994) (lf 954870333855924252) (lf 10470137994) (lf 10470137994)) (node (lf 131403384971431) (lf 117660629778496) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 101165002326036) (lf 113813078204559) (lf 113813078204559)) (lf 16712130803)) (node (node (lf 5838921751) (lf 1135026963804553306) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1008916274136842312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 115459861659686) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445859000902036996286)) (node (node (lf 8117288054694580748428) (lf 123155503644696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 1004423674189283364) (lf 16980091037) (lf 16980091037)) (node (lf 12986944728738600452128) (lf 107764488110136) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 9298023796645367906344) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 81373255860236) (lf 110514274869385) (lf 110514274869385)) (lf 138554371817700)) (node (node (lf 44531361882121) (lf 1335372) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 16643981388) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750395921) (lf 828752495148138532) (lf 53331750395921) (lf 53331750395921)) (lf 2056315)) (node (node (lf 10330428896601853558792) (lf 12885426192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526455) (lf 1117005965339246668) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 828760191729549360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105537)) (node (node (lf 1319055) (lf 9150539907251877609496) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 1004418177973239864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 108864268189756) (lf 942187) (lf 942187)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 136349911810076) (lf 6509830161) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 1004423677276291154) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 13288210502) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261243017) (lf 92369915805712) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 113261375242286) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053955576127045770) (lf 7231952416195958210572) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8255332403)) (node (node (lf 1220629) (lf 900825489529700416) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 7379562420672666271798) (lf 12685090965) (lf 12685090965)) (node (lf 8043744303020015894674) (lf 111061680865316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599021)) (node (node (lf 10537361547) (lf 1008919572671741968) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487963) (lf 8265123247394833252438) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718556701) (lf 990899676335603760) (lf 68725718556701) (lf 68725718556701)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 9150512887853136592924) (lf 1466531) (lf 1466531)) (node (lf 56629748359175) (lf 747672308155727880) (lf 56629748359175) (lf 56629748359175)) (node (lf 16040911047) (lf 14764802140) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 13087473688) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 51132727140365) (lf 129751768203276) (lf 51132727140365) (lf 51132727140365)) (lf 16711983317)) (node (node (lf 117108257235077) (lf 963883580894396494) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258023) (lf 7896134310629814681664) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 97867675353126) (lf 117112149942421) (lf 117112149942421)) (lf 2105595)) (node (node (lf 85837127663781805736280084) (lf 756688305382555672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 9396019212) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471708) (lf 852016) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196615) (lf 119858042454056) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 107761266884616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846266603)) (node (node (lf 1140973575) (lf 11275624488) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664260750) (lf 138551351017536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999912930287337614) (lf 103364025614356) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880279)) (node (node (lf 14429659287) (lf 83567984181264) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558569) (lf 7896161336625625464904) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 11408900138) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067521)) (node (node (lf 8117414157133615890572) (lf 9150404799263056248856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516151) (lf 11140849702) (lf 516151) (lf 516151)) (node (lf 141302345474209) (lf 909828286778523704) (lf 141302345474209) (lf 141302345474209)) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 981877083783921704) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490503816) (lf 738667310071709708) (lf 13490503816) (lf 13490503816)) (lf 1958123)) (node (node (lf 82208726765350394861289480) (lf 14228414548) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16308953267) (lf 136353267253326) (lf 16308953267) (lf 16308953267)) (node (lf 63227757764691) (lf 90166933192740) (lf 63227757764691) (lf 63227757764691)) (lf 8255135803)) (node (node (lf 101715094462601) (lf 14227767312) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719529) (lf 1008922871206674508) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817045) (lf 846777889042399280) (lf 53332555817045) (lf 53332555817045)) (lf 3219847)) (node (node (lf 1269903) (lf 9150593950447406153752) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151800) (lf 1004418178778546244) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 990895278289190972) (lf 1892581) (lf 1892581)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 7600959364060951412764) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182341) (lf 1826920) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 13556645962) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812294652502150) (lf 105564055535632) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101166412513416) (lf 123156980039726) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132727140427) (lf 8117396131735627300876) (lf 51132727140427) (lf 51132727140427)) (lf 1990867)) (node (node (lf 10182728842672787832836) (lf 1135012670153392192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515669) (lf 9150539923744552026166) (lf 1515669) (lf 1515669)) (node (lf 1744981) (lf 11006705700) (lf 1744981) (lf 1744981)) (lf 141304224653501)) (node (node (lf 14698111123) (lf 981902372551442448) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 9298167937122211463254) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 108858631045168) (lf 123709890977949) (lf 123709890977949)) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 9150548916650155622428) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821735768159698950) (lf 801715503818473480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15503777959)) (node (node (lf 42333143965709) (lf 1116982327987077144) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060967) (lf 116560715481146) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 91269397528596) (lf 59928551661581) (lf 59928551661581)) (lf 2072789)) (node (node (lf 14295474325) (lf 981901280086278228) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 8043744292016778559552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832803989) (lf 101166210285606) (lf 14832803989) (lf 14832803989)) (lf 2105535)) (node (node (lf 86322065875085) (lf 102264782405656) (lf 86322065875085) (lf 86322065875085)) (node (lf 1423172670715281436) (lf 14966489108) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 778327) (lf 8117477217419641045042) (lf 778327) (lf 778327)) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338427527) (lf 7084369471799921393704) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 891787499989942280) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787)) (node (node (lf 11745222795) (lf 13087653934) (lf 11745222795) (lf 11745222795)) (node (lf 26941189333009) (lf 123158724870216) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523156041) (lf 990873288056635412) (lf 44535523156041) (lf 44535523156041)) (lf 16577650871)) (node (node (lf 14429642887) (lf 11274616848) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 8043744296414825070664) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 101166478721066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050873)) (node (node (lf 221207) (lf 9150449835259330035736) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 122607894986800) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 115461069619256) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326257))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 8265069178910537269288) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829174317131) (lf 91268860657676) (lf 58829174317131) (lf 58829174317131)) (lf 16040943823)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 136353669906516) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618214931) (lf 828752496758816804) (lf 50033618214931) (lf 50033618214931)) (lf 16980598971)) (node (node (lf 6789122479188201341064) (lf 16643981328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526441) (lf 1008926169741606988) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 945857082320945200) (lf 68725718605909) (lf 68725718605909)) (lf 3326211)) (node (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 1597507) (lf 990899676537126980) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 129754989428796) (lf 1876131) (lf 1876131)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 1008911880453062808) (lf 927827290380402716) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8412670170696942895236) (lf 6789032397843495747592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 13556842570) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033385995) (lf 116559171977232) (lf 5033385995) (lf 5033385995)) (node (lf 10994736881380117200906) (lf 105565330604086) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 107761535320076) (lf 59928551710789) (lf 59928551710789)) (lf 16712098005)) (node (node (lf 10268876947) (lf 117660831105100) (lf 10268876947) (lf 10268876947)) (node (lf 1351829) (lf 8265123232001670463546) (lf 1351829) (lf 1351829)) (node (lf 51132995510293) (lf 801731996492890150) (lf 51132995510293) (lf 51132995510293)) (lf 139104127525053)) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 9298276025712291807322) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218709) (lf 1062960569982206000) (lf 139103322218709) (lf 139103322218709)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 15369314469) (lf 95668786282536) (lf 15369314469) (lf 15369314469)) (node (lf 127008023060679) (lf 9127198728) (lf 127008023060679) (lf 127008023060679)) (lf 13282196222757367775272)) (node (node (lf 9887797112474236461060) (lf 13087506460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 91276186993368266130636814) (lf 109964048269376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523139599) (lf 9932505108) (lf 44535523139599) (lf 44535523139599)) (lf 8121147495)) (node (node (lf 1677910035) (lf 1135024764781297750) (lf 1677910035) (lf 1677910035)) (node (lf 100617327796375) (lf 9298140903429819285568) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248573974) (lf 107763280150566) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023663)) (node (node (lf 121506840682637) (lf 113259898847256) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091067) (lf 1004418176631062564) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 8117414170323392626744) (lf 1827031) (lf 1827031)) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 7600923341861002149928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 9127657480) (lf 57729796874309) (lf 57729796874309)) (lf 1639378441399517284)) (node (node (lf 13892968591) (lf 12886237248) (lf 13892968591) (lf 13892968591)) (node (lf 1369129474381381648) (lf 14227767372) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523123217) (lf 747687703466000420) (lf 44535523123217) (lf 44535523123217)) (lf 1693423836756623464)) (node (node (lf 31337759301653) (lf 1008898681950502928) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023577) (lf 954876376337989708) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 111062083518506) (lf 138003407855819) (lf 138003407855819)) (lf 2105593)) (node (node (lf 778263) (lf 963853888912982040) (lf 778263) (lf 778263)) (node (lf 35737953509409) (lf 1826864) (lf 35737953509409) (lf 35737953509409)) (node (lf 942181) (lf 7453367414664683094076) (lf 942181) (lf 942181)) (lf 3309875))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 8265123222106065813544) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 909804095509233676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040714415)) (node (node (lf 5570207763) (lf 16913031292) (lf 5570207763) (lf 5570207763)) (node (lf 12416606357) (lf 138553095848026) (lf 12416606357) (lf 12416606357)) (node (lf 102158438020456222074355730) (lf 8707691955289546227748) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846250171)) (node (node (lf 828750302635278472) (lf 1008911876090232848) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 7896161339924160348238) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 1062950674377408560) (lf 68725718605853) (lf 68725718605853)) (lf 3178765)) (node (node (lf 2214830105) (lf 105563585773596) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 1004418179181199434) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 111063828348996) (lf 1892515) (lf 1892515)) (lf 3506497))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 4362346521) (lf 117658213859356) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 1826896) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 13154189380) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 105564793733166) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509461643) (lf 6936777489418304241676) (lf 129206509461643) (lf 129206509461643)) (lf 2097390)) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 10403094675) (lf 10403094675)) (node (lf 1466533) (lf 1008901980485681198) (lf 1466533) (lf 1466533)) (node (lf 133605361377491) (lf 107763145932836) (lf 133605361377491) (lf 133605361377491)) (lf 114852675792889672121417788)) (node (node (lf 6107389979) (lf 123151745384464) (lf 6107389979) (lf 6107389979)) (node (lf 9150449853405433495704) (lf 9150593980134220103758) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 53332555702301) (lf 891820483057057840) (lf 53332555702301) (lf 53332555702301)) (lf 3457297))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 1134992876326453276) (lf 1351843) (lf 1351843)) (node (lf 43435608825863) (lf 6789140484234552836104) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274567) (lf 120953259130960) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 138549404860432) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064422562) (lf 123157516910646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162629) (lf 115458116829196) (lf 59928820162629) (lf 59928820162629)) (lf 16980582629)) (node (node (lf 86321931657349) (lf 138549404860492) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 927847081589702720) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804051) (lf 91266444820518) (lf 14832804051) (lf 14832804051)) (lf 1007711)) (node (node (lf 51131384569869) (lf 92369177608216) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 846753702135431180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 14093533232) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 11274911784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 828737105206640648) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8255266891)) (node (node (lf 85771370446980) (lf 963859940924637212) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971407) (lf 119859653066816) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 8117396136133673811988) (lf 131405532717199) (lf 131405532717199)) (lf 16712130791)) (node (node (lf 10268893331) (lf 1135030262339436640) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 7822347338732888768584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 11140923430) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105473)) (node (node (lf 8117414157133615939732) (lf 136349643374616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 828753595129593894) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 12987084341976450695200) (lf 108863999754296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 900812289551695912) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490503876) (lf 738667307924226060) (lf 13490503876) (lf 13490503876)) (lf 1957999)) (node (node (lf 44533509398541) (lf 1597516) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920815357025861650) (lf 16912449612) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750363153) (lf 846766893926055972) (lf 53331750363153) (lf 53331750363153)) (lf 8389615707)) (node (node (lf 10330428900450345598984) (lf 13422362640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416639145) (lf 1135020364117164108) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 846774590507466800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248821441)) (node (node (lf 1564833) (lf 8265105198911463276568) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288176160) (lf 14966784056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 876579) (lf 111063291478076) (lf 876579) (lf 876579)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 138548935098396) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115941660810297348) (lf 14764728412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 115462009143366) (lf 7047258181) (lf 7047258181))) (node (node (lf 756688309476966532) (lf 1335312) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101166412513444) (lf 116559910174766) (lf 101166412513444) (lf 101166412513444)) (node (lf 1053962173196812426) (lf 7453313345080875483148) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7718199347)) (node (node (lf 46730922074131) (lf 927847087293972544) (lf 46730922074131) (lf 46730922074131)) (node (lf 1548473) (lf 7822284278442500816950) (lf 1548473) (lf 1548473)) (node (lf 8929188018558074372242) (lf 11006509092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139105067180221)) (node (node (lf 12550643867) (lf 1117005965339246608) (lf 12550643867) (lf 12550643867)) (node (lf 67624059232307) (lf 9150566962934502342742) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718491165) (lf 107759119401008) (lf 68725718491165) (lf 68725718491165)) (lf 3227925))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 9298113862040845713436) (lf 1351717) (lf 1351717)) (node (lf 47834057990151) (lf 747672311913824264) (lf 47834057990151) (lf 47834057990151)) (lf 16040911015)) (node (node (lf 13624500363) (lf 819744752580083736) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 109963645616186) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 90169885884436) (lf 59928820162573) (lf 59928820162573)) (lf 2040037)) (node (node (lf 14295441557) (lf 1135020366734786638) (lf 14295441557) (lf 14295441557)) (node (lf 93694038668630720082395158) (lf 8043708263219759530048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916693) (lf 6936804525309719674918) (lf 14295916693) (lf 14295916693)) (lf 2105591)) (node (node (lf 85837127663781805736280076) (lf 9150341748868272947224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 14966423564) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 15838576688) (lf 1826911) (lf 1826911)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 882780300735184904) (lf 1646665) (lf 1646665)) (lf 15906726091)) (node (node (lf 3154255887) (lf 13087604776) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 13422395464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770998050958) (lf 882786896194338836) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880247)) (node (node (lf 12282159251) (lf 963853888912556048) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 8043735289215570313288) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 6936777505910978658346) (lf 51133398278219) (lf 51133398278219)) (lf 8658034785)) (node (node (lf 270363) (lf 864774696439644184) (lf 270363) (lf 270363)) (node (lf 516143) (lf 14966636582) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 12348686392) (lf 140752589668572) (lf 140752589668572)) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 1008898681950797864) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490487432) (lf 90169349013516) (lf 13490487432) (lf 13490487432)) (lf 1958119)) (node (node (lf 82209907356971112272592904) (lf 14362632278) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550824083) (lf 138552290541646) (lf 12550824083) (lf 12550824083)) (node (lf 47834460741651) (lf 97867541135396) (lf 47834460741651) (lf 47834460741651)) (lf 16980599027)) (node (node (lf 88520954912905) (lf 14362001424) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107875993) (lf 1135023662652096588) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555817037) (lf 882806686598234160) (lf 53332555817037) (lf 53332555817037)) (lf 3252619)) (node (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 13153894463) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925349) (lf 115461338054716) (lf 1925349) (lf 1925349)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 7822320292945868685340) (lf 12953329817) (lf 12953329817)) (node (lf 1026937276696404162) (lf 15838576735) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 990902974870585418) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812294652502148) (lf 109962102112272) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101166412497032) (lf 136351119769646) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928820162635) (lf 828739304229896204) (lf 59928820162635) (lf 59928820162635)) (lf 1990835)) (node (node (lf 10182981044251920580612) (lf 109962102145096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12684927125) (lf 8265105215404137693238) (lf 12684927125) (lf 12684927125)) (node (lf 51132995625029) (lf 129753378816036) (lf 51132995625029) (lf 51132995625029)) (lf 16980484317)) (node (node (lf 12550627467) (lf 1008926169741606928) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 9298276023513268551766) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 111056043720752) (lf 139103053766869) (lf 139103053766869)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 8265123215508996046876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 828737101985349640) (lf 118211393167559) (lf 118211393167559)) (lf 1108016365720617126)) (node (node (lf 9887797105876965343236) (lf 10469269532) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 25841409253391) (lf 123157785346106) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625468941) (lf 828743699055116308) (lf 59929625468941) (lf 59929625468941)) (lf 1876181)) (node (node (lf 14295408773) (lf 1008922875703066708) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 8265105220901695832128) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295802005) (lf 828753597881057318) (lf 14295802005) (lf 14295802005)) (lf 2056439)) (node (node (lf 103914386186381) (lf 105563317338136) (lf 103914386186381) (lf 103914386186381)) (node (lf 1423205656265465884) (lf 1004400584444756004) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778319) (lf 11946033202) (lf 778319) (lf 778319)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 819747496258879528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 9127460872) (lf 57729796874311) (lf 57729796874311)) (lf 15772246187)) (node (node (lf 13892706443) (lf 12215148598) (lf 13892706443) (lf 13892706443)) (node (lf 35737416622097) (lf 136352864600136) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412365) (lf 120956211920916) (lf 53331750412365) (lf 53331750412365)) (lf 2039929)) (node (node (lf 14429905047) (lf 92364077334544) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 9298122893429356281928) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 828755796904312874) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105597)) (node (node (lf 221199) (lf 7600959361861928157208) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 103360468844592) (lf 1564847) (lf 1564847)) (node (lf 140752589668512) (lf 120958627840056) (lf 140752589668512) (lf 140752589668512)) (lf 3162419))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 8043735271623384268840) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 765688905688498188) (lf 58829979623499) (lf 58829979623499)) (lf 16040943791)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 138552693194836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222141603906) (lf 101166076067876) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846315739)) (node (node (lf 720660063086346376) (lf 16912449552) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 1135026961187029068) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 12348489776) (lf 51133398294557) (lf 51133398294557)) (lf 3350935)) (node (node (lf 1564815) (lf 95667980976156) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 1062957271447494724) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 891820483728162884) (lf 1925351) (lf 1925351)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 954848888547278876) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 76974940848136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876165) (lf 129755928952906) (lf 1876165) (lf 1876165))) (node (node (lf 5033517067) (lf 116561319460880) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 109963377180726) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 108861046964236) (lf 42336231399437) (lf 42336231399437)) (lf 2040051)) (node (node (lf 117108257235091) (lf 119859854393420) (lf 117108257235091) (lf 117108257235091)) (node (lf 846777896962130068) (lf 7600959383852160712768) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1531274456545771588) (lf 828753594659766310) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 1056891)) (node (node (lf 33537051025429) (lf 7084252369413516525592) (lf 33537051025429) (lf 33537051025429)) (node (lf 102816351084699) (lf 107764958093380) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890928797) (lf 655408) (lf 123709890928797) (lf 123709890928797)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 1026913085091496068) (lf 100066832859176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118210990497927) (lf 990866690986606600) (lf 118210990497927) (lf 118210990497927)) (lf 13282196222757233557544)) (node (node (lf 85771370446980) (lf 864780749122306076) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957943850287122137102) (lf 12885524544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 990873288056373268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121147479)) (node (node (lf 3691192343) (lf 1135024766928781398) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 927851479636213832) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 111061815083046) (lf 135804116164807) (lf 135804116164807)) (lf 2023615)) (node (node (lf 121506572181645) (lf 116558433779736) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 11006369828) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 846777891995222072) (lf 1827023) (lf 1827023)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 8043645199630836695080) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 666609713886167052) (lf 44535120437257) (lf 44535120437257)) (lf 1639370194860933196)) (node (node (lf 26939175854093) (lf 13087801408) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 14362001484) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 91270471270436) (lf 53331750412305) (lf 53331750412305)) (lf 1693423836756623416)) (node (node (lf 31337759285257) (lf 11677319184) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 963883575726948428) (lf 66524279021593) (lf 66524279021593)) (node (lf 120410684874907) (lf 8117477213021594533930) (lf 120410684874907) (lf 120410684874907)) (lf 17249018081)) (node (node (lf 86441664369572614215221262) (lf 1008889885857775640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 70922862534705) (lf 1004418177570586674) (lf 70922862534705) (lf 70922862534705)) (node (lf 876647) (lf 882808886426894396) (lf 876647) (lf 876647)) (lf 3326259))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 9298140890235679752232) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 76971183046668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 17181819116)) (node (node (lf 5570224147) (lf 900815593925050414) (lf 5570224147) (lf 5570224147)) (node (lf 1515699) (lf 136354475212896) (lf 1515699) (lf 1515699)) (node (lf 120410953392339) (lf 846766895268331556) (lf 120410953392339) (lf 120410953392339)) (lf 16846119099)) (node (node (lf 828750302635262088) (lf 954873077803057168) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288604825) (lf 9150548944137946316878) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332555767885) (lf 882808885621522480) (lf 53332555767885) (lf 53332555767885)) (lf 3293453)) (node (node (lf 2214830097) (lf 109961632350236) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 14966931530) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 13153992772) (lf 1990891) (lf 1990891)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p22632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea61e983a887470f4c1d143a187a60e8212dc22904b50976114825c855708ac1554513880a144a286c4050a19095e114825688971004225454d8b7a15322a5c5bd0a9515262de854886830f541a0434587aa0d1217bc22d05ed1136200844c88931004224444588021112223c401088d1236201848c891f100c2474511880a14422a2c5bd0a89151e2de854687db0f441f643ef87a20fba1f5c3d107d515a62dd85688acb16ec2b245638b76158a2b3c5bb0acd17462dc85d08b9f16e42e745d58b72175276ec4011db93b5e1b98ed69de31874740450b880a142a751c22b1d453a461098e909ca316f47284e5787aa395a40ac05110293bbe33986869ddb058c775c8470f2f21ac3cb41058212041474e8e848fc721ac3f14ee9831e070a773c21307e13b9610b83f09dc7186c20f4ee18cc2198c3044edf80ce01cc2354edd80e618d42264edb81b20354015440f87ee103a76cc0170be6032276bc3d50d96052c1a24ed58b621d4c2e34d83997e360c0d08c829da7053475e4ed184020eb40c181ac9d9f1d3c2c189cb04063b364278ecb835a1e8e40087a29d93061c37684eb0aa93b1e37a83a28b9716c42e54ec5996a34e40d08c749d8719bc33686089d830f540a583409d7f211c434c86b10d1272e2d882030b06171a4d4c9cb1d7e26ac1a889a89d7f0d741ab8a5493970d7c1aa835b139538ee0338043011d27563118e3a822f0fdc01e81171d2a103a4d7c9d5135d2c465888a0c9d7b16f4368843d0a953aee20186570c112c4656583ad15710e961e983a494c707840f5817494b30114033808e8ba708642e947c58fea1f124eac9d506b20d3c52c49d594c60d4c58849cd80a6107a4d7c9cd135e0d344ea4eb19d6208440f581c69d7304242884eb79a26145c6834eb585ee00ac14f8197074d3ace033825a8a1716ec2de850a8c6718cc317874485cb08941724eb1842205d2287c4050212143a757c6f507493ab63ad83ee9d5710142874ea98c3a03223bdc8410ef53a9e1e8821707820fba752c0cf057d0e9e1e983a69d47195c05782aa859f0f5c1674ea187a2084c1f5467b859619de33d86770c11175e3b185d688ab118422a8e1287e71d9c1f94c1d983a30dc0728c78983b039c0748c1c9d3f1cdc39686e29d3b05342a44e9b83c207ac0bb4e998446027c14e48099082202274bc1e103d605f274ac80b0f271fd43c94e3b80a603226dac6351c75357e6da838b1abd3a4e3b3821b07e13a461e1875b07e13a3e3a683e49d1b0fdc253861308193a2e20085bf0b7a11320bfc76702fd3a2604f829a8faf21c43eb417f8b72086c2eb417b82f6078c0bf4e878216144a198c3cd066139a61e48e689d0b100403680dd08990cde19b8e3a9d0737fc25a8ca29d03012c0644e7f814e122a3e3c8810f8d39f6422879f90f21e7a73dc14d02f91bc637886ef0c1139e62b98ae0847f33a4691826518750326113823e818b031400880c884b308a412c4e77814e123271dc2291c7539d61e883f29ce706142ab482b8b7e03744154e71814e123a267c401059e133c039844c9cdf16c41078e690b9239b63fe884b909a212a735c3cd069a39a610783e89ccf0124082802a9ccb1bb40c3839a9cc719b43a2459f8b72167c2e941cd80a2106a0e5c1cb03c2073211bc611046d3986315805f0865397e33986848c17182c6ec4e5b8dea1d1272cc1c1018d376e41988810f2906fe0df80c0847309e411a4233843e08ca0ddc21f047106d605f81b5037607e242fc0c319251dce432885e8c1718646ed87731cb2188467b861f1b8a00fc3058e5e8ee7188467b861f1b8a00fc1fb86191bb6182c72d87731caa10323b9c62119ee187c6e2803f0c1620243b987b71cbf08d413c8d769cb7127425a8dcb014e324a72cc7b70ee620243108cf70c3e371401f83f70c1639646628e5b081a12c425a8dd7192606fc72ec0490181396e30f8e551b8939663db87731012188467b861f1b8a00fc1fb8dd90c1639646e5849d081a11746e74e598c3e37142f985ef1cb639642474e5b8c4233dc30f8dc5007e0fdc3058411094e373a72cc51b0a3a375c2ac8dd49caf1b540ab83449cab373c22e8dd89ca7039c6bb4e518daa055c2a44e4f8406077c2e387a51102210a3c8c1190f6a21843c8476f8f661dbc42f865e9c9b013420d4e4b8f3221344364e498ce21a12723c1e503c60b3c39e83469c8b19cc1674e43879a04fc36083330dc21f844408866812f1bcc2b24095812e003c04a48598b72175a344c40310b11a0e34187310d11216632b80af0919041e37e83a2820b041c08281f8905719f426742cd87ae0b3240cc14b06d205d2409c5bf099d20464208810901b21c4409476b8ed62032003c007000218a4123481587fe20623dfc8710f7d1fae40788148eef1ddc3f547718ee220aa3b6c76d10b11f6e3b887da901f1db440748198c3e14dc20f42c987ae0b223ecc77310311eee43887ba8f831f6443287c09c8321243c3c8630f0d05460a88155005505260a9814f0055051e0a4814700550fc61e883f09c7f1bcc0c885649c7b033c16b80f29c7701cc12d43e787920f9a71ccdc50a2e375271bc1e303d6072271ac1e503da072211ac21f0469247e48f84eb1239263639a872d031e0e9226ac4e109c613544c64e3380d601bc0fc4e31809a107a717c20f07c9) (q (ReplayFast.packedGroup 6 0x3e9e2ca85d48877036c338843a9f4b063c1d34fa38e5a1a1a7a9c0791ea53e8633e80dd09a13e7e23282909ef705147bd4f9d814a3be632882a8825b083c77c411f823e04b401547a58f4a03c278fc20d1e3e03ca7cdc4ff0a913e662d881411352172a7c2c67d1f093e5e0f983489f2b059c7c9c7990fc93e460218090904b12fc41288489f1f05040ef4f8d8b0208247894f8b82ae152a789cf131de938be3a58e2e9f133b6c1674f87880a100c2b14f8581ba0b3a7bdc6c306613a8e4158ea31cd53ca67bd816690473ca441147678ece17527c1c1ed10253e061b68e750e5e1cc47b94f7f8f4606ba7bec24110993dee3cb87789ef31e8c3824f7787961fb43ba839b02760b7c1a24f7583da159a7b9c24b059e07cc1a34f7189fe3942735c0dd1cd53dbe3c0880a9edb01d47ab4f6b842a17427b4c04d1dc5221e443808e8833011c20c4f4f8406044c7a789ca839306442ca81c89def083c77b4f6783360e9221dc43b09a13d9621b84669ec70f9c0d787a10ff93d86790840e9ebf19b41544f5d8ce23cc27adc8331086172a2d0c7590b413d660c5818d00553d5e12082949eab05342a54f53827e059a3d2c7870f493d4641d88209e9f3bac0b44f4d8d9a1d127a5c4731e9319ac25f4f4784261d941f84f458eda1ec27a1c7fd1096172a7a0c6fd074d3cfe3b487af03753cf61d9874d07cd3cee0ff8f3907623c5279cc5890e9610ca79bc739074d3cd632882a69e671d347974f318eca1a1a797c3e70e0e3cb642a87f89e57049c08d802a9e5320dc29e4f2789fe3a72792c20d00f23c8e2e58eeb02cd3c863dc880a9e3f39042e54f1d83e605d278dc6ed08e6155a747c3e51d1e059a78cc0d309810dfe10b837f1ce93c5e0a2853c9e2b1ba42c4874b1e27211442a87049e23052c1a24f0f85ae033c1f38e8901e10bd637c819305ea0ea23d1c7a310f93c3613280ec9e1707940f981769e13052c1a34f0780ce0962717ce2f08653c1630d84169e07085442c4f018322159a77fc63508953bf608981ac9df710dc268873d0a953a263c487fc8b4316847444ef98ea60f9a77bc75307ce3b2673684329d6b06bc73e84329d4b0d6416c83e09d1f1e643fe4e89842a1752739c1850dce13ac2aa4e6f8ce60b32735c67d0599393e33582be9c8f1b9c2aa4d05893e3412721c85510a538f60f9817c9c5f1c1c4d7c85510890fce1e883f293531dd44214889842639d2443c06300ca07e2442c2171ce9220e0ef885091030064047487f886e152a2e4c6e70b9121e606880f290ef1d2c2c48ef490e719cc165410587ae0412438c22d1d69133e1eb84ce836b01240da486b8b62393a33dc3d70cf5171e3a785c690cb0f24737486386ae390a430c5b31d9121361e78ea4908326a44d7483d87923a3a400c6491d1117262d98e728903079c7234237843e08da170c7531cd508e63088238844b08941704231843e08c21f4c3c907d10a76111829c8537088c14d43fb87f6120227cc20b1c7910ce2d885c886670fe42194249879a0cca110c221049109161108244848f088412342bf879e0afa15ec3cf057911f61fd847c866b0f3419a432f879a0cba160c3cf05810b9e11282e685c70894171440d879238ba1f2c3c907c90f8e1e483e287c30f241f043f787ee1032205c3f7081510461fb841087fb0ff427c443187f210c221ac3f9086913de1fe84f689fb0ff427e45578b66155a25fc5b7097d1e6e400879a8fff20043ff47e790021f9a3e5c8010f95077e42681de8f4321343d04827909a209a3fac84d10791e2642687888f3321343cc400d8fea00323eac7f50fa91ee63fa87b88f031fd43c047df8fea1f7a3bfc8410efd2096431882480c321ac030483790d620da42ac87910ed20ee43c883a906321e4418481d90f220723d5c8810f551dd644087749073220441c4833910220ca40fc881103d1fb644087ec8fc322043f047f390c21fca3f4c8610fd11fc643287f08fa321943e847cf90e61f3a2f5c8710bd51da64388768905321c4414472b91121caa429c8830e552146443872a8f5b221439547ab90fe1caa2f5c8510bd51ea642a85ea8f4f214c2f541df8f56077a3d2c7a903bd1e6e3d681de8ef31e9c0ef47758f4a077a0c4c79b031101863bc8060801b1dd400647698ed20032299c0510a66107a1cdc3cb073515562d985548a7716d429d453d8b6a14f2260c5b7098111ee1fd847a88ff0fec23f44fb87fa13ea77ac5b10b8d170e2d885c28b8b16c42e24ee387fe3b8a76ac20f1da93b1e1e98ec6812f16ec04b45d78b72175a52cc28914b13ab61e88eac87e7086c1f945d38b72174a759c2291d6538c61ff8e30939b0ffc4e64e9d8b7a3a7275dc22b1d753abe1e98eae9d73101475c4ea786ee3a9a19bc635066d39a63a98e689d33192474c4e7f880639fa743c6991d0d39c62018e708b3f08542cf4e658796399273bc4031ced39861fc8e60839b0ffc0e64e4d87fe3932722c3d71c89041e1e981069c7f166c71f42cb87ae0b2a168c3d705a1134e2df84d2854b08ac15242a984560aa2153c22b054d3bce2018e30883b0ffc20e441b87fe106a2b0c5bb0ac110661ff8418883f0ffc20f441787fe105a248c4030921122e201848a8913100c24444cd8b7e1332265c5bf099513462df84d086870f541a1434787aa0d1a1a4c3d50691) (ReplayFast.packedGroup 6 0x2fcc3078ae11e3e142c01e840f10161ee431c85131d0e0c1c5ee80fd177a08dc13e82ff17c92f76285860f022d144e570863917e6142c78f860f022e03d428980fd01f62f7a289c5bd0b761a54289463997e6142c5708f1f0c1e00f420788050eda2fec31c863b06be2f9c1898bc304f22f723c8c03b0f2208d2806c6110c753d168438fae906720cc4334bed892a2d82285c50b0a2a2fb2285c50b0a362fca285c4f50a2a142c60885191815303628d908097ab184413c90411e8a08d25e2c03d081e200c3eb80fb05ca3ef408b4bbb85163aca5dcc5ff0be219925dbc03f2019200611182af10012e965da8c010a6e30542dd850d17aa2ef45d28e71102a420c5dd8bb9178a183c24d8517176e102a5fec5bd0b7e41c25eacbd5176a20545f94bd597aa30543088bb50a1a14dc2dd803f175e08d473887b710120fdc207908317fa145c6084bfd981a126c5fe450d8a5e14325eacbb5182a09e413e831517a9422e30d8e4ca083184413c863a9edf16ec2df80a709213c7e2298bf29dc718a415783230489300618e8bb497f718a43138ae08a6f14dc83a8bfa847300dc11c4bfb8e821ccc34049cd8c462732218c4bb086114de5da85370e821ccc841868080af18a402b8273048d2fae32882aa8e37083c3a983e91cda3b522d2cf6f07ed13d62dc85bb0a621c6c2d2442f89ea10bc3b44bcf89be034478f4b6b82e20a2c71d4ae18b7a16fc5e78edd17f51cee0288ee28a6f14dc5da881518222fac39d8ae116d62fb62858c0a96d7145c5b54ae18942142c2dd8bed0a9e2b825f5c50b17fa30045f5851709662b7229bcbb50a5e14dc28a8c1520820c745dc8bc5177a2eec307803920fa2ede2a78803105240fc1848bb6a083305428a853717e600dc308904120fa3042820c611208142262dd85bf1cfd1b7636e908790d21eb22d2ce310b7207a40f885bb102a169238dc71b0b4510c602f862b08614216295850a9ff317b47fc50838e2e16e42dd85350b4514ce30d8532a103127c20850419e42410283fc5bb0b7e02bc32b84909d0f16f42dd8e86a07300fc81c507d8966104283dc2530c1141e67968704a0ef17fc332450d8b7a16ec286450b8d2a142a2d2c1c30b491436084850c9d0f101474350758b7616fc839c64f091141c60348446a0df2b9c571857115c141b637f819b074d3cbe3a686e71e5d1a3634686e905cd3afe2c286df1d7e3bd2835c217070639d2834c229044e0a3a77fc0731dfd419e2d885810b8e419675f86dea0c70ef475750618eba1b8a72dc7571cb5417e1b78346a0bb017c12340cd819a077a3c5c8290f152dae274856b16d5416e38e9056a0b31bcc2b04b6b8ac2153c2508b6aa0af194433250558c9e1232829c657091d197e257865ea0a3168c2d681910ad100ce13f8032a013190c8044fb58daa3ed2827c445089a01a423747c380760e2c07d829d0f861efc3ed87af05ce41362ee81baa0971d441f290330dbd412679e90478eea1fda7b1c2011ec540e681c8234a08b104440587b9037540f638c903ca07f040c81f50438c2e410601f81baa07f1a3c27d5005a00a214281ec6192077193c33250398f6e202420850378ea240d636f83e920671ffc437503187662aea817c5ef0bfe1ae2816c7bb048d40ae010801301853fde0208ff6a0531c743325027855e0b6a3f5c7eb08f9409611a8f2107ed408e0078019018503060ce80c0a0430d5c1ae8a9c9ff317dc33242a587a60f541eb82a71ff20a9280fc3930722220a80ec7e30ef128f651e82d71485406e42e87b904654066313863aa02f05047d790159c96058a809c64f1ced404630c87170d71403e34a81090a5e3aaa806cf610469400680082329fff3ffc402500b8c4e4002804c4970cbd401e007841a8e870df437147358e861cd43434033806608da802c5b701a6077a801c23520031ec47ffc76d0c753ff61ea83d71ff718d4039825c9ff317dc00c825c9ce3193c7384ff781223fd600c80c09fe701a42254e318c3e38c23f2c7e50f32058a7f8c3c513f93fbe34a86b89c6314c47184fed808e106a7f5ca9705ae25d27f3c3d307ae3f9a7f4cacb069e2aa27f3c0a505490cce22d862700b20cca7f2c7350e7e1b8a7f1c047083d3ae634a8eb89fc30f2c37487aa9fbf1f843fb4fdd845608a4165437f8eca0dfa7edc75d0d013f6637487069faf02d40ff81ae9fab07ac2b44f4981a63d227e9c14d02ed3f4635f81410a79209610680d1104a172a1f5c21707d53f3e0cd86ff0ac93c4e3a58f129f9b3a241f4476783061ba41cd421b84361d9a70bc56f08e6135c70b4fcb8ea63f2610684e70b953f1e361814504913f160a086bf0a753f0e3978fc08f531ee43d44c4784f633b2613cc27188e33ec13b8d7a988f0a1413f8ce4984f30dc6238279184d38be3748e2e8fcf172c7de87e7109d3f060a4802b05d60d12733c0a50456399a7dfc7651ce93eb61ab8fac9f7b0d5c09f86c104913eee42387e3065d3ee60d281a718c93ede7db8afd0ae6283a7dbc5710b1228227dac1570a993ece3738e2e9f6308240b34faf8d7e1b7a7d6c13f1e45062e0c581c29f57387c656849f1c1128e62c285870ade28e27d4c13503850c0e788814b060605e2517c5850b0e15fc5174f238e9e2e1e1048f229333063c1dd81c2931f2e1c4cc84d7131d2e1e27284d9170d))) (q (ReplayFast.packedGroup 6 0xe1483050f584321cc442c50ed8e9643b2879c585157d43c61d786e90e09430e2e090c2a1df1cc485750ed8b0a170a85ad0b5149d43ae16a8968a1d315fc2c08ae6a16342c44f744db92d6136c4b350e792da0b5452550c3a1864052872c0a90551438e7118dff08a63832870cc011ea33d4460350df8ad207ac2a6482381a6051441150dd8dce061486dc7050f471e8c0d64f4b86ba3d2a86cd0ab1f59208e21186c31045435e13c8261185d2e1e3a58b869a870ecc5054ce195aa2b4426b8ace84ef09dc6704cdd99ba291a670cd1104c2350a66eca4f09ae2922546ca8d09ae2a5213bc27904da3372135c28504d609dc6704bd3816a0ecc5e950d58412197c3928dfaa1a72a1c1ae8f4b07560ebc1d98a8513ee063c1d282df05d23b2454150d18b363c02867cabf05ae2a2a866cac105ae2a32865ca9905ae2b32864c9b105ae26da85bcac905ae2a5280ac96b12d2135c4b94b09a02a1b7a583d0b7160e13645844be5a18e2c0c5f28a0ca18f1d3c2e550c5816a27fa861c4df09ca2b6a766caf51572160c0c18ecd0b8928f651e90c312ca0b4c4af50c392aa28f651e82d905aa2a1a860c2e91cad42fe0ab8348a17b186434150bb877e3d1a85cc5c109ca2e9285bc4df151942d64b982d5152942ce4a482d513612a5e528897505aa2a5a858c95305aa27da857c37711091c760a2853a84371c7410d4167827e1e5c4348167050a02f2856c0771f5942ae03a8290a153092c14741d18f7a0742411c8230981376e6ed8166a14f16241d98f52a14b0d4405e50a388422d8a850c24b06ce0a3a84dc1412135316e17490629853316c14282791851427e0f583489d9304fc1984c5b9a2209dc62d440d8ea63b24206509d8e9e1f9a84dc4230d7e14f23f3c2090fcd42662c98566873f0e7c0fc505f937e417c4e44add95ee161456e509786ce0972725ce4b02cd42561748344a127059c72586dea123055c1a3508f86ea0fca846c03f046940b681687ae9c0308147005025807e409282ec20d0b961f3e72080ee83a318ac82e41cf8f9e1ec411a41b39e9e2b0a0d8c1b1039e06ca0b4cf1517c905960b481d102c942260ea81ac9dcf0efc7735087816a291a842c7e3066139f62c48be51cfa06ca841c44901b20b22840c28304d23382747c7511d1d41fe037825aa0fb029c0615075808e0242835c19b075130ae03982589847308c1368c2a867301bc19c506789be343a7c5c0c301aa3e2a7d1c751040e3e8a82fc6c10cbd4116398873d0dc540260738c6e9feb34541368cde9fe31d3c10485ca9fbf003c7fa4e6189ae3d2a408c13f170d1ef63de88111cc10ce619c825a9f67086442c4ee380223b8a7d3cad706ba2af27d1cfbd1fbe0f927ccc35113653a3e1038e8e9f1b01d40b34f4b840e3d2a7c5c0a505913dbe77685ca9eb7083c7a54f539daa39b42064f4b8ea63d0c20640bd8d821b8205cc0bd000602e279ec2fd03853ce60c783a49e4b25dc1d789629e3f290c52983af14813c6e05280c29e1f2b9c55883af157d3b8e00c8090818f0e9c7d28197018d3ae602080c29d4f01a422440078c52117431d885710b61eec404800707ed015e3dd80569d4b294c4f783b314853a263d588670dbd3a1e4a98963076225da267ce85099d39ce39c8fa29cb708247cc4e3f84da3b8a606c03d1819197e3a490668c1b183432f4e018ae23eca412c4df104937ee3a58f8c86070da41814df7840a3d4a62ac20b1e1d31462738f24989f2ef444744b78c2e12da625c0370469312601d8234988f00e48404c1f87a6396a60cc03920f93046306900898170f047f84c0781a63d2a600c1871e3515de2bb8e7297ff081475245c78b62171a5eec61717b928860a98a2097f7052c82f4bf38ce213423b3c3b10ecd2fb610a8fa697cf080479e41c9842a07225f2c2031e7110363a9840c97c714bc75c4bdf8eb63a9a2ddc5bb1c7d2f7601f83f697a71364068820b107a3a240774bbd85aa23325dac8dd05a623325d7cc2704ea0a0c6154ba594d2137c5374b638daa3e2a519c59914650cc636083308b2b16547b54ae1814a02841664a3389fe06442b24a2380e2111a4c3c62d0891260e03681f889ab13544c1898709ba2d8a4c1c4e709b6260a510c251068d21961408287188d18e631c87918f2203940748c808f23307c0738c3c8c73367c2dfcc5701c6328a22ac7910b7e115422d86388b7f1e442df8c4b08ae313a3c8c79110c927b614680948f2311543c8863890cb16fc624479188aa118c6fb46398c723802320c0fb0f2118e623184591bf516fe2df8c5b08a631422dfc45d08a2315229bc66f04b9144e33a86088a1b1ce4409450b8ea6219227ac6970d7112de01f9044885f029415543f98ec241aa111c351069e27b20f8c74f1f5d07a63a782091eb63f1207ecae107f207a40f885bb0b7e03f4842850b175e302c29b8035021a13d40e28c11034614342898bff20fe122c83a8bd30132306411184b70176288c50e842f0ef9144e2a784a1144514362dc85bd0b762884518856f1465142e07e8e31182242245ff90851816153c5708c070b7616fc25d8bec81fb2b841fc8bfb0b7616fc78f8bf30c1e03f429b8c01176a2e94286850b175e2f0c60c8c0b17c6087c01f868f0a2617ac40183f7093a39fc5ff45138c82190c7b78bfe8a1703f41848bb481fb) (q (ReplayFast.packedGroup 6 0x6c60c783bb036107c60f8865f0d822a7485389f887330eac7d241f19586429c50241e983620e8c0e8c1970551067e842877882d30f3c0b0c6e90d7e3d1204ec673217a058451e90b703120bcc04e81d112ca19c40b48961202a26c20b4c6712186257c338896b01a60d7444788911d860f3c39e8f5b0756067c4a981690d463c920cfc35d033e04ec88141d18ce605840c482f3013a42dc1048a3d04be199c33890cd01a2137c8638843103e13040f48fe903a226c416b8a9c83d319cc17990b7041219c486684df218e210c3a78667104a11c406885b1217a1ce439e912103e20d7454388df079e3b0c881813b03d6055c3ba8ac503d213a42a8911283e31cf4890867305e642dc1048671219a137c86388470fc642f439c81f105ae23548698a9906671a8c76141f18e7a448410490c7108e21a446f8ec32206055c0f88ac485e743244a441899fd62b2a04ec34b0ce6058485b8a3d217a0274448888f1d860d9c4b086c103121a944b641aba14e25da0cfc74f041216c48638f5b1ede210c0cf87748313082432f86a312ed02763398161216e1d3c104834b0b6228f412f90bd0cce19c486680d109be2094863884710861e5c3f18869103e13040d581d1079e0b5c54e83cb027e1b047d684bf066202f417981630eea1eac19980fb013a0e642a9880f0311074610490c7108e1e5c3a78a830fce12fc6fb81d08797237446f88ac85e72b0c8738a9c835719cc1b38a3c82d319b439c818f1f4a0e9411582a905e606aa0b3c9fd05ae27da0b0c673217a1cc40b08a9712ea2bfc338820d15da137c1ba8e7507da084c1d58a0d07e20f0455c8b031e2a2f920b0c673217a1cc4333873d02c225cc54a88f311ea271485a8671040a0f3c7618aeb0b6e0dd473a83ed03c6084c50583f107822adc58081830e921ba48818aa7027e1b0480241618ce642f4398874f02ce39d41f681fb04260eac0b08949133619c41f883c1137a26d44e484df1e2a172a0b0c1670e620fb41d58e75042607ec3a785b10ce642f439e816112be254c33883cf07e20f044b5896312ee034c0c186e90b123bd44358843027e3ddc4b0416182c2059c39883ed075639d410981e303f619cc85e867102d20d5c3b389f915460fc41e084df15360f2c55547678cde19c433683ab0e7a44841a2876707720bb48848ec309be22f446d83cb9e2a431a0b4c7311cea084c33881e3217a1cf44678169117a22e45018ec309be26c488189f882d31cc41f68e7503f619c40f185b10ce642f40b4876707720f0455d8a9915de2aac1e58183019e137c09f89a9218d1d9e39e9121068a0f0417688fd1d8505a63a7873107da39d40fd83ab03c619cc85e85891dea211c42187970fda05a41f88767027e26c40748fb093631d3c7b647679e2a2a6a0b4c73d22420d1416f87670772236c1768ec282cf1cc477381610ce605a41ba90b104120d2c3a785b10ce642f4338836507e2233c4af896112c625ac0b383cf027e060c0698778919f42f433981d70a0222b63528ec287e31cc41dc81b103c20fc20b3c95502ce2582280c8d505aa233a0ebcbbd11a506c63368739074a0e9c11682f1055206ae0128ec282d31d3c2d88673217a25244d888ab115a266c8598671041a033c761836d137a137c4e0850102d2210c2198587137505a61e786670e7a207c78c81d708421dd409d854c82c31cc47738731035639d41f681fb075605844ba89c715ea2bfc506867102262bb426f83b91d99058639881ab07da0eac73a81fb02c227145798a0b02260ee41e08ab71602060c37487490b1a436a0b0c73103560fb41d5874f02c226fc4cd89cb07720f044da8f151391058639883ed07560f640b08a0518160ee45078dfb13f505863a7873107da0eac73a81e303f61cf40b485830226272c7679089108e21140ea818306ae1e5c3cf81610362038c4b0909512c505a61d5896d0ce20ee41e08ae9156a2bdc26f816883570dd40d550e7827e3bb20d5c34b0ce62a5c85890b50e9e080c85990e70b06272c0898f4f1dda21140ea813f0f3e06ac071836512c1439e8738a8ea16742cc4d3512986f6445a893c12902f53bae7758ef4a24b082432f4dfb8dd237ea891c18f07760ba41d25121845208b41a1508983fa3bd442388450f2e1e7c41ad08902c514867e28521106220d27b3c5b50e72199c2c68577158e20ec55682e91ecd20ee7f086e9076221d438245778b6a15dc373883b10a5447e3cf81ac8a2719e4289511d841e1d4c1a8911b8b9612fc423511985e20e9288ac7490dbd270e1b39114897f21a47d741d78e72199c0eb8181030a12fc4e184710a0e15a288ac24b2229445e097817aa22b0bb41a151138ad22b1a0aac5490a8a05542245111957a0d3c54f510f880a10042a24fe9a0423fa27c0c2df074927062d887390cce26f44d9894913820f340a286c1041a03442e58825108e210c23888370f561dd429d8553030213a42b489c289030db47c0824b09013db63f38f6d1f5944361ba83c107d9442e45588ad0c1123e647b88f90c11442647488eb0c11441e47988f50c1144161b48f10a2070bb41a2510185da3c42776c20902263bb44e54ff59fea09e41308d46a1ff140474e50fd9122223c30450fb8c1214047284baf975e0a0461350f98432175a87bc67314792a2654482d712cd42de85b8972870b) (ReplayFast.packedGroup 6 0x30f422f8d8a8a231a642884d8f9bc62af2629cd9118a6363c2288d949b2336246c884531b45277e1ae89de9bd33fa44db4de393fe0eb45574ddd844e08ec01549a59fd23e644e3477986ae1de247ec8fd1349371e1d68ab091fb0d7447e4d879f4e26e262bc6172049314e22b845d1b0d310e7a18e6897cb083c5dec7530b9639b40964af794160eb455b42238ea21b5c360822320692bb61b3912102ae4244881907a83a33b1c0e88eae9423284425284951bb928466f484931bc511ae20083ff08d51e8e37481830f461c1a4d2ca11069e269241dc19510752ba624f8dc8954708345514abb8b023c4a551c0b50b0e3ad254bcc9101c6310a548c4df13b52a2e02f8220951305047258fae90db03a47ca4863826a072a3ccc58d1df902f609f8863017a0904436879905212a1e10690c69383083c2e547cf8f9e10ca288c10b0a21136e17484db07491e663cc8f8c93530104048499f83c217520edc74f00f2139c62881db20b916fe3c885be933b1ce439e90de91fb267c1a8899c91eb371c6ec84531b89236e1c787aa91ab063c79e83a4919f0a341448346917b00fc01d8cd0915b1d441f248919936379c24f8de0865f04fc197486b8c5a113241dc5690ace14142d6445988b2118c22b8c5288b3317422c8e12906b28847e0482398ae37fc2308e228fdb18b4222453786ce14da3f3c2031cf9163e2c7857d16e91e563df88008e87194c24646ed814602840fc459fa172256426b895680db01b4224457786020ea226dc1eb068911c6336866487e307b41d441d786ae075a193c35d0a0107f609d834883e30dd41f641e986ea26c20ebc74903fa044c3bc416787760bc479c4145a09e119a04ec09d028a1cc439e8742828b075c34f809d8ce602740b38188813b02743988fb302ce051404e90bd064e15dc3388673216e06c426d81f10ce60fc4338866708e207a226dc4e709b515de33786710e7a43fc0a6910f0a963b0c00e8448864f0c9c0a2809d097f02348944471a23a167a1f8cac512de0b5c548432782ce43da0a2c14521f20272160d0cf12d107c633990bd0e7a0fc43e5883511be3b0a0f4cac112ca13745438ac1158a208c54e41b195122af20b4c7170cc905160b381450ce606220a2c1670ce642dc04e816702d219cc85e814503620d44339873d106a1f2c2cf41b1a17a19cc04e816702d2051410781b1106a167c360865f0d461fb20d8c73d0f9620d20a2c74f0b6219bc338866d0e72199c39e8a8711ba237c56083cf0c121f2c54e86c103e205144fe81b1155a2594412857708e2210c3d58fe10dda2b348688ac6828b1cf446e866f0cda237c30487cb153a1b0454386711582034c1e7874f0b62199c2c189cb10861eac1608acd03d22ab40c186ed10d62b1c0a287e715890b06360874f0cce16c454383cf1396210c3d587c7108e20dc2c1873910761b9c5568ac705e2066c1d48299055202bc1608569064e13a4283853b158907c639e88dd0cde19b446f86090f9616c433381f103621e543518acc83e31cf446e866f0cda237c30487cb153a1b0454383cf0e9e16c433389fd0406272c0f8884710862b3425f87ab03d22b1455686ed158e1f9e2838e9c8f970da4880459f95060b5c4b04577841a137c2e541698ce6203a0b3d0ef013b027433987e705e5058610083b3107a40cc88a409d813a19cc0b0817f0311058604e873102ce167c0b3809d0ce642f439c86670e7a05841a5835706ba0fcc54e8a8711ba237c561867122463b0c5608abf155a440c17685b701a604ec0ab8343158a090435f85a1159a05a4102896482d30f3c3a4858b0dd23f8439588750f961e6c3828391058105862bb809d02ce19c433990bd03621684339880f147a199c3f6874902d2433486785b70b1605843ca83c905ae2a0c54286c10dd2390c87847958e922a1c5568a9d079e1ba43608e8882c30d9c0b041698e9225944b489631e4a162c878887d0ffe081c1f241618e9219cc85e8667219a16dc35c86971cae05a41e482d71522058454241698e922a1c5628169155915de85d8166879743ac54541678fce059c85e83cb0d4a20d2290c1e30bad059e3f390bd0e7a14840b3834b06ba4084890857683d30ef40f441678fce14843388673101e059c08988910f2a1a8c41ac66f0cda19cc85e90fd106a0b5c469479583fa2a1c5608a9d079e034c2db813f02c61e543f08775066206040c182df20c62ab2448c6730e7a0fc485e85770d4620d6337866d0ce642f487e8ec305ae23522bbc8df0665154e5608abf08e62b1a290c7e70ce219cc85e87390cce1cf42a9834b06ba408454388dd11be27f45618acd079e3b0c089858d0e92440c17681eb02ae2b1435f85770a423d9c56384e9078e15a434483a88aa719cc3f38167112219cc3f385530fda203c08988348aa71cf433983f103fa42f43f6880f0e92044c280901711be2b142a98ec2912319cc3f3889102cf059c4a948918ce61f9c44848358e9207f441a489183fa28f41b387ed0e92203c08988358a021de454e480f95862a3c16b896c8fdb432c4bb41e98cda1ce417881e88a03044c10383b30b1a20f43fd87fd0f2e1e8441a41d7a17a19b433790fd0ce614040eb47e782fe02723bcc13f0d822c220ebc66f0cda19cc85e90fd03ae3b0a3b3c1e30a91154e0ab910287e3234c89083671769)))) (q (q (ReplayFast.packedGroup 6 0x42e44f0c44303ca2162264c44303ca2164264491789522ec2264c44303ee16bc26485750b62153448684cb0806245c4cf8be91745245e22184c90a9a245c48684cb0ab2120c36885b113c2304c30f846693c31454256491b880624045d144ad981e12942568bf1175a187c77949178992110c2a68545121b1cdc29f8b428a9b07dc0f985af0e8a15342008441086e16c44cf86f70abb186433f454d8a9a157426544c9888607cc39e84c90a95240644b861f095523062fa86070d7112ae25589008ab716bc25588c10e8a156c480cbf5094e306a460cb9f094e2e823ccc58d1ef21e62255c4a509562fda20ec61f083a005430446798cf21104268488996760dd444444438ce2110c2d7881309a207d422090c7118123fe30f84169183100c60b86190c9e278244bc4030c324242221c5150b5e16c4338881309a2100c241843708822fa420b8443122e305c0fa86091d7608a4168889717a22f2c4608901055e2f62460c5cf0ab21d9c80848978e4e074c2d88409094a24640bf85cf1e06164c47f890d112e230448d82d71e6507d62ba869503e9245e33884d1086e2fa428a84170886129c601444389a2110c22084371026120c20185af0b62304c48b8609219a07d634881f50a91245e2d880151242245c2eb821901222d6a609c4030d2a156430485cf1241300e26884370a2a430a5f4c61f17e2186460b84a71826405a44fc6190c3e22765f48c0309262fda283c89f113a3f54866873d0a26141c2a450cd8dee1d1440986cd09061822865c72703b21c8c1d98fd70f4221ec38390c78cb239225f4c497094e2fa27b6c7310e5e3db27eac5f90bfa11045d14f6396fa16448194bf98ce2132a0cac19500552e8e28984cb09a2120c0f98f950c112dc65f8845117f12d6e5f8845f174514360f581f30a1a15a25a4cfd50a912d0e0f684c50ad115162a3854503e61cf42684b358b6a16cc5c8876314612c162718b708ecf32e4364876693c327843044a3182fe16d42d98b350e4e1c8c2e78f030ad6265451883b31ef22c12592c6590d052c162d985b503b23f5c5b8459d8eb2167250dc5b70b6607643918b49164a2d6c5a18a1b130219c41d980b510263d8c7cc82d71cd62c1285ad0b516b1430e20b8bf0970716cc2d885b70ce22e0a85cc5b10b6642d64cb90b389c62dd27c1c4cb099a1cf47bac1f30a993c6626584cd0e723dd22b1c5610ac61ce47c1499f923222942718920933b1d642c9899f1e311bee4ce84ca8def1bdc37d8608969b19c44094991969a138c4c850b1815a123a84cc73d0986153284ac015004e04e2799c3b31e6542463278608a11311947f650858b6a16c457c507b855a3fea019c7b9006541762578baca02f16dc2d89016a0a72fc4609c45d1825413e053802a94d7188c20d4a698142029c4094a678b6e16d45338a69086e29aa81bc27d189140d6084802aa0671d8c2e750258d923a7280bcb3f168a40563b18e48a00b1a3c172440d8eb60fb20cfc75f0ba503e6107840c81ef03e407b80fb033d3fd61ea86cb0e893fae12082ce9fd319cc53d4f99815e414a039c0731f313f3600a8023018538ce719825c9f4f18042f98664993f327464f845319553e6631a84489e433fd47904f958da2152a7c6c4050a063b6a155c6731c8a0aac165470385960b3406c825a8d13415434480d5059908e611c82790f661f4416d42ab81aa0aaa0e7c1cf05b515d634986910e8904ce37385750e05048e09181331db5393e09081311db52c6e5ca83af1635034e0698e4e8d8b1b1c36286089eef1d841bc88889ecf082c7b34f0986e63c222cec59d0b9d3db621b887f03e613427b3cfcd01e53d863388f458ec61a1a7a1c6bf206d3cf643486de9b5310dc7d04ce586ba39a24f0c023091d09c61dd8fa484cf099c4f0827d04e23362248c64f0921238e31887448fdb186c20e41279dfe0b3c33e87ec8237049c08d83d71db607e40c68f2a84c3098413a8d3687cf082c1f34175829605d2470c8e111c600aa036c5f900d9099e6bd826719c936360348092997f36346d4851b197d310e39c872d0d0130561078c4281fb03f460a4efd843232e63af885894f71d743434a778346069c65c49f193e229ec2b88a76858b0b1477e49f18b0627c278cc6f321313b263ad910c9d7f1b3c88149c38d9e270a693c3571d9119ae3358f189897185462547cb8d9e1f2a0b3c6f902cd33b636690fe98571b548484b2b8c6a30aa52dc7491d7d2786693826319d918be31786731e0d099e1338d1e939f296c4e789e11655273e1ad835f139d386e7028ca9093e386a4f0c35913c1194e0228ea88913194c2444dc7957e371c500498780d2261a79ccd0f1a82099c7114f259946385424f8dfe9e4333ac6d682671a493c5630d8fec9dfb019c12c4c6d8e721cf42a681eb0ac931ae636849318d537ee6fd8d849dcf12b42598d889bf7339c1338d2084d709ac6fd4ecd957a142c56a4eb59486269c1ae8a509d1312bc24b8ca09847373c62284631bb12bde57b8ac893e315b44f8426b84d6435c6114e7da086185c01f8f6094b726b4538835d14b509ee13d8c2c9c97410c7908bdc84b318bc12c4c41988209f46124e43985a30941318c369bf730f4692826519d5378e61e8dad04e634926c8cd911876368c2308d8886671acc1994d959a6a37641398c449b23) (q (ReplayFast.packedGroup 6 0x16dc2d785b514521b2473144c58986085410c81e102fe131426385910d721d9c5be8b2d1702278c43f8a28898f159439685ce898b164c04b44c390b2174465c87130b221ae2221c5b70b6200b457541998886245c5fb419583320652241c041209d110e25784a7175105de1088176883b417460b43318e3219920fbc6f7112e159a0f7cf7f0e0900b685e81ef0e5e110c88783311faa3db40fb802d0e621cb42d884ad09fe3e6c20e81eb09061594304853120a62462256c75d0eae1ae2221c1f72109106e0fa846708de0d6c0468a66866307bc3b18331069616cc2da85b1171a106c2568b191cae1444728441b8b6216cc0f7841b0662110c5ac85b5171a1cbc26189eb1d3a14ac82944c38b6216cc1ae8765167512b62d885b308360cc41a884ad1675110e2d985b10b6a3db45c6433183ee07bc2d985b106621d5c5cd43318836110c43787ff10ce1f840fb81ef0e5a16cc0e981dd0b6212b459d8331115912b63b281ee88871ca439186de86630eac1d983af146e2c744c6912305be0cc458c441b83de1d8c0f785b30b621d745cc402d83de1d8c01641f58e0a3cb4456402d8b6200b42d981ef0e5e1cc434a85b5171a106c0fa402d8d2a07bc398872d083a00b435284ad088607bc3968695005a15940f5872f0b6a16c42a48b72888707bc3968695005a10e62b281e10ba100b635281ef0e261c9c0e987230b6a16c401681f70b5a2e545c4875d0eca2e4c59b8167163619fc43e87ff115a0d741a889e70f962c5a20ec4cb1686204a0fbc76303dd00b60f786950c0e1814398872d0e5e07d421b8b43102612142a481510ec623fc38985ad033a00b434a86970d1616d40988be118122fc45d980fb0a360ff43c5811883eb3dd426841ef887213240f786950d2207dc0fa850d0a9107d62d78b8303e907de0f78695099216bc0fa84c30a8907be26484390b6207dc30f84c703de227c7b28b4483df07dc263841d03de132421c84430b6215642a284370d6e2d420fbc4c9083a131421c84430b5e16c40fb893709fe151421b899e898b101420184010df507de2898fd517461bdc3048483102607dc4868744883b07bc2648439088616cc2d88b8b0a4e106c2a241ef899210e42d985af0b6207bc4a0841d098a110426181f5112e3922263c61f20a5131626484c50d2a1512262c5b3087216c40f78943128213242218b8b098a144c26881f3083a15147ca852b112e12ac5ba44c58b6616c430f8b7108ce2d6220ec4390b6216cc0f7894112861324262841d1f06132c34a8512898b16cc2d8889f16e910762d881ef087216cc264841b886e42d20f7c4c90872110c2d881ef0ac63c64202869509fe14fc21b844116a2106c2a68812883719d420e905283df132421c84430b5e16c40f781ed03ee131c26285750a9a1cdc368856509fe24dc48d8b6c83df120c26484390b6219e40f787370e721a4c37984d1086e141c00a85f51242106c332855a8a0f100c2d88609112e187c2ad859c83df132433c84030872110c2d785b103de157421b84d118da13fc2af893716da2404283455d8b5e13240f786790906100c21c84430b62253c49986090c3e15742558b6c926710e422185b1002a17d4499494f8b5e13240f786790872110c2d88619112e0054499c937083615720f7c6950aca07ac0f790990ae9157626484390b5e16c427f856503d607bc84c857509a210dc2ae8619095616768298b448abb132426884370cf2120c20184390b62267c30445078dee182424185668993421421cc5cf099210e42c8859d166910e633885b5088613245b489330b5e264421c89950ae910e6338855d0bae07947248b09102610e444b44c98b9e15ac42c817f1e06078c0f285071df613242c8859d1435132642c81e303ca3bec2838f0302fe13242e7856b088616cc50b8b4f1642164c5a090cb16a5141e2e7844f0a0e23fc82945078a62414a264c5cf0b66132429385310b22151421b9053130113262e784430b6616bc42c81e303ca079c4c98507130a187c44f90530ab225fc21b85448887110c2e784c90e2e3922264c51509921b5c4a786b90d221a4c22186710b5e1d144cac1e710b105861a88160929f1864724493d8c321992463c5ad1f9d22260cd86ff07491e661c1821707dd110e2d884430b6a2be2264c4430992421233fc7050b162dca264c4430e4e16cc0ec81d30e4616d42648fb310b205fc2e78f0303ca079c444867f14621aac5c8467f8ad63ecc221872703b21c8c2da8593127a19fc4ee89a313a2253c1d98f791fad19fe221872703b2074c39185b50f32231c3388bf30d3e19fa49ec5af0b6a24f43388bf30aea19fe4098439112e19fa3ccc79907662b12444cb8f13d22ce451a859310fe2e5a264c4430a2a132447f8bed0e4e07640e987230b6a21640bf85cf0432164c8298b23143227645ab887f87661e62264c4430b6616d45aa8995088616cc2da8b048887110c0f281f30992222442c85b30b62265c5cc887f21662d6243fc6c910fd22262d885b3088613244f08b5b16b210dc06e8b0b132e07dc0f281ed0b5e2224769854516c638cc58c8be3179a3f4c121808d14f92c262338fe308d9222628a87290b66074c0ee87230b6227ac5cf8b1906ae424c584807701d2044c53e8223111228da5cfcfb50a22395c1a58367212601dc53e4b5b8992) (ReplayFast.packedGroup 6 0x8b418283091bc222f466883db046e2f540e787af0f6a1ecc3148625055a1efc3f487d11a7a2cac7fd82dd076a022c17580eb01ce03841b0802b193a057424180a51bfa356c80f8e9885c7184414182df046624ac3d787b30f62380c3eb87d10eda41042f086291a7a0ed417280fb19a214bc8078e571549018623286db0db2113c28f80611b6618445f88bef0db61b64141823312561ebc3d987b10fae1f443b690410bc218a43128d3d076a0b8c17280fb19a2148c18d882f11b637821dac32106a2043e7fd82ad05b50186308821f08ca2fc45f78dff0506113c0348421080201d411683050612378445e8cd107b608dc5ea81cf0a3206943d787b50f66178c3148625055a380c3f487f30fa234f45958ffb02160ed41db82dd01160c8401586e901c20d8404c87ad02ba043c03087688a3f145430884651bfe1b6c36c8283089e01a42008e05125a382411987b30f621dcc3b68c11208237f42ef86290c4a183432e8d3d193a08a424180f50a3e36cc182830905d6378445e8ffb07b60ab40e7451f84661ebc3eb8bf117de24ac346851f1062214a496c6d70c321c5c83b90109257040c11987af0f661f5c3e8900506420d4419182db20f634f2490c2751237185c5db4919851236d248bcb2b1b6a39ac72b8edc921f12a462b490d850609d468a430386ca085c18183ea92031d9477748ff89be3ce247ec1411bb63f42461c67110d522ce3af86c90dc5227e0488045051d10be328842e913b052c83f487f813a1a0203ec87f113a255403e8948913b01ec03c89a690ff29144b38077137121f636a90be90df0c4c1838e568a9b153476e4859a18a259a3ccc6210191122e7cc8e6b09151e2e12582ce8edf1b2c7844767827e407469347298ec21e62393c1c71c62070a2dec5bd1e991c8e30f841e8a87150c22646fb8a2e1bea389cd491aca0e2c6b646fb8c2e3062370c04320691ab61e6813f0f351a4e0f583a48d17290455681f18eca07c2139c6cf05da0d22137c26f04e61b8233fc76507d919e637c91188ba3139455145cd85b20d6c73445af84c6099461b427b84f6347a2d6c103200916962d28d051a15169624c84a91a05123e327848e8b3b081c7a1444385a6110a2cac6030bea19922c8c591191a32442498c8e8b2316446e184991b8116462548ae88987130c6f440b988ba12a42d280b88ac737146ea851b1989157e74184af094e32722aec9e514f20d64599455b8ab63a2470a84a31945156e7128cad0932387a2a6ce511b6915161eb87630ce61d12295c75d06e21b8a290c2eb068114367ac81c28a0f02340bd4035806a068405d44c98c2a1dbc62544c795422afc1a88ae4898b18a431d44c387b22692255c20704162542221c34d0486347a21cca7718be069463d441d943e2dbc2c48b6c8837014c53541f5a05a08d20f7c7650d01079e06e807283bb16241018f1283b31ab434e860883333b0c343402d888606640ee802d0a1a187c2e885cf03c21d7c26381d38d2a14ac35c402d888607742ca850d0332187c0bf802d0e4e16dc0ec81d30e4616d42c881e7165a28a426481f50432130a0f3c1990c3e110c0ee8591083e004401681e710b2130c397872d0bfe1a542468b4883cf066430f844303ba164420f8015002223fc71885950a1a0ffc0bf802d0e4e16dc2d781d903a61c8c0f081e303ce08642e68ebd03de10742a241ef8dee41542b4869520221824364864b0e8907760cc802d0b6e16cc20d8e3116c2077438b841c83bb106c39181d303b216cc2db8727005a110c0bf81ef165d0666221817f005a1c9c2db85b303b2074c39181dd165e106c0cc81ef970a07bc2eb4199805a16dc2d9871716c2227473f819883df0854515898b0ad60ecc0f780b516c1106e819844283bb110c0bf802d0e4e16dc0ec81d30e46143421c861903ba106c0f08219098a131c25584c909fe141a262c443005a1c9c2db81d903a61c8c2c884c50a0d106e0ee843908861434829817f005a1c9c2db81d903a61c8c2e88cb90ad616442628b2716ce2cfc5b285070766106a262c6190bde00b444f8e770331077622185d7005a16dc221859520a62854237807502fe284c2da8a290e52074c0ee8723043226842628e510ece23f48498a2c898b110c2ca802d0b6e10e42628559113e2872262c439005a16dc22185950c3212ac50e443988861654829802d0e4e16dc0ec81d30e4616d421c85f9098613140f182190a4228a475e8a148a43110c286817f005a1c9c2db81d903a61c8c26484ff1d7a2d1c5a58b1f10fe275a264c4430a1a05fc01687270b6e07640e987230b6a2cb45c089e310fe3d8a21cc4430b2a14340bf802d0e4e16dc0ec81d30e4616d426486930d2a14845968a2903ea164421c41f597022df42c6887f0766278c77e8b7f0f9607d41a88b128a431a4434a84430a4215222a2c50714391326221850d02fe00b439385b703b2074c39185b50986086410a84c5099224b449788c31166243c27f887f125513262da872303a607642db8727005a110c26284050986078428686f70c1213242c884ff03ee12ac5af450d8eb2164c2e744c98b6a1c8c0e981d90b6e1c9c0168443098a130c10c81e702fe16bc35c875f0b9e15642648507113a192c3a286c916fa2cb45c0887f13c5141e5938b6713b621fc5ae44c988861d7c10a81e7005a))) (q (ReplayFast.packedGroup 6 0x2646ec860f006a102c2f086bd0c5218944018bc7179232cc6948d2f0fae03ec5e282e70fc60e3c3d640998dae145435c86950ac500d620588050eda202c3c088030f760264172863b001234dc6df8cc9048e00d41578c97014a355a172c40b101620143c987810eda18ec6df8cc9007a046401a819d018a325a0e7c68301821874122867305ca03540e782ce85cb19cc343872f0d06030430e8227048a01a42008fc112320b2c328829a853b373c6ec8d3501c3183c00340c1848a02e40ae800100c20a74070809d0182043e57080c281831a1c3ab87330e5a1cbc14786351ffa41a412f844f00d210047fd8835014e0284409844d1ca2395c2a086ed043a06f478080c10a2a246c087906f19f1038614e82450d060004030844f00d20b9416e8cf701c2315a172c40104522cac6da86731dde2b847e140e19bb2185c01f82350f621db4200863b1b9e182c31484931a6a372c1148db5014e193c0a480e0853b0914034808f0002018412f829c81c31004114863501c236d2122c0b90d060004232804101160914305829a85bb07ec66d826d19f50a76227829d0563315c67b429d9b9e12a4649429b8d06027433282618eae1a1a122c64f0b2208965238abf05b225a20fdc27904c105763b18004821f33d424984a719e639c467e4001800201842278921013a043a08bc7c50d21045634a8896821f145436b86870eae03d634180eb8c3241dc35c40c180d21004343872d2056030c06084830142204c76e40c180d218d47458ffd080240ac06280c309062b847fd833d1ca21bb428881bd1e0102e63b28005813a1a1a001ce23098a3502000c00301d6148c000862919be08a405c8caf008603041ed828300d2100416d82ad013a3fec0028fc10e5e1a1a002c0eb0a4602e4657830919de00043148cdf050603041ed800305b60ab47fd83210bc2395c8078d1302060b943ee88091dba027411483ab00c2183c22780690802008425280d707ee204c01c848318dd000e0758523000218a466f86250bc2177c05c8caf061233bc06086db0db2018430787cd0fa61f5c404800505ca0c9419080031ff500160758523000218a466f8229017232bc02180c107560184307844f00d2100400280f507ee129401540038f9a20a43eb8229177e2f046878465089e01a4210840105ce0e3c1c6838b0f5a214467188370fea0b0c78b80031a1a02bc3708d1307fa13f475b855680071f4c40487cd101a2efc5e18bc10e6a124c1fb8003007211f463784bd1cce07ec0ef40018a4603ac05c8caf061203041ed828300c2183c227863b10ae21743eb87d500020454190810e822b33bc1ed82db055a3fec72b900f0b5a344a000c52305060184307844f0c76216c40488570f7603ac05c8caf061233bc02180c107b60eac2008cdf051e0c8c71f852f0442338c1a080010456052425283f681d702e406083db075601a41138045063a18841838237090e33041588cb48183030418e831919990306680831b195d02e629186db0db20a0c030860f089e00f405c80c11a1e2f04680830519de03ec0758d17094e3a344018805100e1f5c3b687730c76177c2f086250cb60b9417386e91fc20d5c43a81170a3a1c12075c0fb1a1e00f4141860f0e3203ac1fb8803101620143eb87930eda18ec2f082e505ce0d5c1c48115033a027479883c681d7124c81e8d0c81830c1c030803d0506183c22783190c4236c46f5823701f634e431483230c76215c42d87bb0fae202471f8245044a3a346ac82ad07123cd46fa40b98a4601841d580eb018202e42008069044e0114815802a818301a4030852301d602e4113804507b604343108307046e121c06081a11d8a0ac464440c180d20184291828301d602e41838227008a188411b8487080200ac07a83db089e188401e860f0dae147c1ab8117022a145428d878f0f1a1fc43b683b70c761c0431486b90d2a351205cc03d021a183c687831f018231bc07381a101710306116803d0c1e113c0348401008200ac07a810b1a26146c207880b0f26030408c40eb87b6018401e85230db61b64141860f089e026425283f71006202c40287bf0eee1e043ea876d006a18ec2ef86290c4a157c05280a30d1600b43068bbf19c6337c14e83b505ba0e441b080eb02ba0a6a306c3070c4208dc6968d1b07160a722afcc6f0c1a31d2252c3db0a460a0c03084650d1a157c3e28691015e02b434584a5095232a46568c6f0e2e193c31086648d170f6c29182831a1e358418383a11b6e0e2c34547c58926127c65146919c2a12a4650468d80460084307844f00d2100424180a50d1a18a431d885d0f8a1f5434890271ab91a4624988011ac11a363468493093a35047128d0f05123bc2346cd0d1a7e183631082368a47148c1838d148a4736e42918d15063237ca2f1c0e71955148e291831d1a29150e397873d0d0d14be1d5867f14a9148e1d58069063e089c0228621046e121c1ed83ab1a8e0ac6191851e80c31194703846500c2371214dc39305360ac444140a997d60a9c05482ce80c3119403480611a0e089c0228307063218846d98de107b608dc69e8323090e147e33f8a9c890f10041a0834303e6052439e86310d22150c30482e3890e204a11bc045039f0a2406440e19d7e1822030c46517e22fbc6ff86db0db20a0c22780690802184403082e31b66) (q (ReplayFast.packedGroup 6 0xfc228fc12f0a710e3e1c784908a37045c7928dfd09323272280c3ff0806224224ecfab093a37f42518c9c894f386c2538dfd094232721edc3db07d6237a25ac025002e06fa248c501080212d42488d08896b140428d8ceb092310342f980250c020ffc2018e7d20861edc4048bdd09223ae470d849d02d23eaa24ec49d0969146e28084b30c2e146a259c4031a1a103401288e71d7212ca28dc025081a100c82187b70f6220243b68bdd1d72146c13c90188a37387424f8caa8a030ffc2008df91a0e362c70382790c4e184480044f586960ffc2678de08967127c63744a7893612cc650446b8a360c6c632440d881a11ac25344b5896a3282269c3ab07b6237c3b083ec899f19fc1ed88de898b0ba41a183410e6e1a4a25ec6cb0a55129e0128029003e005c47044918806101424d85171c31122e35d86bf221e2472133c62b151504160828266890f15bc870440f8b260fda206c3ff0802115210bc2171f7d102e1e0840c8787084c1e18eac87ef100c202905887e30fc42c6858912710fc646285811191050e3b4814309de14ea1dbc67d0802100c06e84d2873f07ac0f181c6871f0ffc2008e111c0a114c716436b880210140a68546867706447c34337842204a40e342dd8d7e0d747e288330dbd0b1610983bf038d091675a838e843b36d47c2400180021a0a0abc96705b22af2000c001043a01845fe81570bee18c431a82ab183e3fe211cc9fd05b2254a0d9c0411b19055e10e80011d4e3e146da81b3048a03740308fdd02ae100411c854884db0ebc55d42459dfe3e1483842398d2a0e7210ec001012a28f40fdc765215d06ce31886d51fe5044e1d78fd8820b07ec84082dc80c319c44c340078c9619343a24003827e0d5c7d84001822600041228465089e01840218045013a1a1c7988763147a0ab44aa8a4f04da0874308800301ce139464e800718e9000e136861100050186034808f21f2044c00082450d0601d42008653013a1a1c79887470e5e1cb43998757147a3fe42ca82ad1f0a39147c488731d0a1a2406581ed03ca07cc06a8beb1d3a14240828f8d021605e42d183a5069607141d58061148e06cc2538a60836708342cf89f11a1e1f3c07c82391c4d01864ae895900c2255a089c041000202747988f8b1479018670b895a806b19cc1304001876e2cac4808069011e010471d8a5900c20e7c31a8db5165608a434184650ce61a1c3ab875d0e5a1d8c16284371ca200045f581131cde0eac0f681e50386045425285271622159c01a834b066e0e3c57b82d907ee2ab42a98d5e822710dc59586730d0e1d8c0d982d915822b2426f81131c4506ce5958db51ca2150421b86730d0e1d8c397875d0eae18d432c833b078e06cc7cd8a4706d6269c5278eb51cc229221b5ca5d14be26ac5328a6109be380219dc229022a1294293840b148d00066da82c51ca2150421b8b2b0ce61a1c3b1872f0eba1d5c034808f00822964030839f0d06119419d80011f3612441e385271d0e102c4b4433b965619cc34387630eba01a404780411c7601841cf868303662fac73781ed03ca07147d4856b075625d401a834b12ca3d4c4b942c5965601847518edc843b402468740619b6a0b141b5833b0c6a01a417483b7011e010452c8e8b16561a0c3398e730a8a448c000806107e20b32030c6350452194410e84cf0c320182162c0691b6a0ba41db808f008238ec52c8b2b0c6a08a434190c1122e0c7c76e82c5077620ac10e86870eba1d8c00043b7873e36d41148069080202241b4840e873f01a431a8db516561a0c2008011073e023a181c3690606085c3978e74873f08a406a87cb073b186419cc6770c121944166421d8c9e186444b86a10cc906ce04e8b2b1b6a1a1c39681b31dba448c75141b3813a1a1c2528e5082270b6413c8ac120ce2b22000cb2b0d0612f47518b2b00ea1a0c03486351d1638ec0478011097a39ac41580dd0ce61a1c3968747120208743ab8db51ffa0e7c1db839d03f20ce400089c712ea121c0d9890d0aba044c4fa439f867a0e7a1dbc3a50336122a0d9c38f076e0b640d944bd965619cc34384a50a99129e4f98a7517a62a02252c6190d2a12b2243ccd301ce3192207c5431f81102e5088ded1bbe12cc64c41b393fa06cc4db43f7947241ba1dbca0b15922714580850115e50ed66f982791a010e3e5278a4313de429c529403b90561532001ce23000634ec66786290076400a001c03f046a1ec43b6800285c7035c17143258d361a9c30442e58422046c0bc429d83ca05e201cc4a900720fda136c5e31c4509161228f20848f011412f8798848b09146a38283062634d2122c26904da0c4c6ec41cf8eba06620aec83b0b5102a632880a8813313645984061880210f487d400180c2000404c803481f713d418f4099811202346ec80990c1609b413c8d35046e33da04cc60b089e032467b809918ad03061df8ea08133113c03484011b9e0264249902b1f9a120c6e540999b9e376467b8c9304f2243a01ac6830182194c0e7868301821874122815d00020184232844f04be027414486870e8e1d5c01a8ef901320a74050cd35055e355204cc0c30cca193c2c840358c3a00d433286510c9e164404c80fb1b92354469882af151a028440940fb8c1e124c6998d530c5218ec3ca88568133374c2498dcc806b1874183831d0632) (ReplayFast.packedGroup 6 0x121a06fc2091edd03362398e14816f15cc101874b21b90096347802480bf08440e1805d83d605e202dc12f06ee0c7a01fc4730b9100de373874d0e0900a605a87a4803f185c84640178d960d0a004c00906320ffc00b8009081a007c146838e802f005c20180291bce0c640044029802e002420183131b9600a46cc4017802e127c473402582060e2c17387c11d31007e76c8008802f002476c85f3004a18041ff80170806007c47380c3094e12748148500803f007c004840d051a009400b802901863202014c3ab099d007e004840d051a009400b885e80131244227840d003e005c0488491089e103400f801701260dec248800907fe100447a400d86f6024a004c491089e103400f8017012212441ff84010012314a005d0e308a21174709400986960f6c014800900161774014800d007e09d411a87af0f6e1dfc404800d0922100402e85dd001a017c2488037188e016a01bc80d0bd21794006805f0ad6124401283f5002e10042028409006e383c72c8ca7013611f423f80bb016e109c0c286eb0aaa07fc3b4883f02223b2a01bc4090bca009400b84f108fe026c01b4029801a124420084031c16114c70e400980120d2c1ed800d00be12441fa84010016087c30b803f04ea08d43d787b7101a17ac3bf88090052016c02ecde508a637ca02dc02507fe005c2008e59193d00de72c840508d6329a014c00d00be15ac2488401080a127c04d80bb016e11fc23e81ff09ba037c0c284250cd213047078821181a447a005c4b3001900261a583db00be17cc32186490012340468b905b19c5002602f834b07b6190c32480090be610146f78e2b20b6358a004c15904ea003401f85db046a1ed43f480290f5e20a432286470bbe017424880370012040c08080ff0016102423b84f70b6a016c1ee80cd0f5a1cac41b87e30f3614f422986dd06c60cd415981f4819b1b0c35f83628017002c0ac800d04ea00fc2ed82350f6a1fa401487af101a01741a583db00be12dc279847b0b6e016c0df8138806f0034248803f0bb609d411a87af105206b425b851500be1ed43f4803700b60f740ac802900ba0d2c1ed86050be604e435d910f037603341b186d70d71033641480370c86179c1fa86c3065213f449f855108f204cc3b4887b019a22820dfc6bb221e247424586c306c506ee24586ab124904e632286470c8615ac429885110aa212c3838ed50272248c207836b123d06b6204847709f504e645482d712060edc49884751251016e1a5805a80bb0d2c3a383df110a237a02dc21711bd00de2da85b309f900a61e683c906c1003602f856b092200a41fa83ff002e1004201840517e22fbc6fc8dfd1c06341c119851504620434006855109e213cc0df8c9d006e026c110851f09ea06ec19d8dc500ba016c3db84770efe02ec05b819d03fe04e43ba879d1b1606b41edc3ab07b508861ff8220867700dc10f84f5037610b43d441bf846212d402f400d8462017c1ff8d07046614542028e03080637f42008df90052005c0df833b096a327401b800d0bb6177c2f281bb0f5e1edc3b588290efe13f4004843508ea02ec0ce891d06d604e2006c3ff1a0e017c11884b5193a00dc0df84051c06100c6fe84011bf212441fa800d02060fda19dc05f046206fc1ff8d070466087c2028e03080637f42008df909220fd42148423085613bc276833b07f61f6411087a6837f0ffc2018dfd004a005c04d81be86770ffc2018dfd004a0fd400b85db09ea06fe0df8c9c8463017c1ff82311c121c5c7d3400d843e0cec2138423001a1da441687af07f90cee10f83fb0676206c40b842b0f721dc41fed04d09f90cee006881b07f508c611983ff1a0e22f428a84031bfa18142f986150c8606ec3d9877304621ae4380865c84630ffc2018dfd080a380c6838233117a0fd41fe82310d1e36cc17f83050ac60cec6f043fd87fe10046fc86271c0d08ce1ff8d07044210141ff8e03085e040c3478d07043e100c6fe84011bf212441fa8233117a06ec3d78829207e0ff4214842b093617aa119c3ff080a380c217868f1a0e087c2018dfd080237e402f84910c0a0fd429a851f1b8a0c6c6f08e070c4e09f411987af1b1617ac26986432022382228fc44f081a007c00b851982e2024227ac21f09e910be1ff842f1b6513d601b809b1e7d126e23c8768885f0ffc17f8305071f37141ff84f51b150cee2698d8a8463087c30a86430f5206ea02fc491089e103400f83ff002e100c202838f0126097c19d8dfd1c06341c2a7823107fe017c110c6111c0d017e20283ff1c06113c00f8017081a0244049851919a20c246d9810302e238e412f840507fe380c2018dfd0a9e10046fc801f0bf61a3c11987af0f761f5c414805f0b5a13f469e8321084609741db88ea80bf017c315822106460fde1848db2867712441c78401080a0cec28b8e0f08a638a219dc0170922113c00f840d0126097c1c78403080a0cec70c8d1309360fc219dc0170922113c00f840d0126097c1c7802508060cec6868617007e08d43db88090df63ae4650433b89220cec1c743f18c2e40e219dc44f003e005c20680910a9e0cec20283ff0a3d08c619d853906120c6c6d98de1207e1a3c081882d0fbe1ee4173823104660e241c580370c2a356c64e842f1c110cee2018405126a0fdc7c3833b0ac224ec0f0872d0baa))))) (q (q (q (ReplayFast.packedGroup 6 0xd8e0168baa866f00b4602433580120ab41ee8eda817b0d5c05e432d87621e8a169c20d0f9d0ae61048a5a856f0eec46a426d86ba3a3a111c3571bed07c61a78fa2830f1d448524185861e005a096c3bf11b9005e00b812d03e20f742d088f311ca223c10684e51e8e237416b8bbc80b723bc427887d0d5a235a00bc2b9111e005c1f7805b0b66061c10583dd019e0f3c1168229119a061415b88ab11ee1d441ae82bb0ffa077c09f814111ae21f4477405b87de223c10583dd05ae07c40968607045a009c11488f10b76166c0c8833711ca22ac15b86b511ee23b4755835d00b63dac111840480b713941364017911e016c15c83dd05aa0cb400b82d31209005e19a822d045221f41b4832d00b624442da801704be0f7444780cf05720f3c00e80151162023c102807702823ca4116822b07220e34619433580b60cb400b888f07ba0b5415c822d04561c4a00bc12d045a089c1a5801707fa22c200bc34b045a08a41a9835f120a005c489432d845a08a4196834b06b20d6c200834b025a08b41138363063d0cb644783dd019e089c114832d066a0e3c03a826a866b223c27288e485a7090c169432d825a07c42d088f285770b5c1f442b78d5607c2157cff103fb0d5c1b58846830b04b4116822702520f8a096c8b9111e04b4749822d045607c476388d9056e23740fe812d030a16cc1ee82d703fe033c1e7813b0eea077c15787f70f921fbc46b83e707c239943908323109904ee116822902760aec46b887d068223bc0a0836911550aee09f90f911550ade0f8812d0eb20adc15c832d11ae23c409f859305750cb646e8183056e0f7416b81fd03fe033c1e7822d004608a400a80bf11ae239405a8c8718e62e9c1918422856f23740fe81ff025a08b4114887d056e0cb415785b511dd0cb60f8875911e223bc2c981410577174c45542b983e208b41158ec711b10ade0f8822d04563b1c0c188d8855f0f7416b80cf079e08b411487750fee0f9c1f087510696005c47b41fd83fa0abc1d688dc855f08b411581f11d8e07f41fb890a83fb3a4c096c425045a08ac0f88ec707ba08a421588d9117223cc0c1820303fa0abc690839705720adc15d88d7025a23743ad836d0806233215dc3dd056e0ae42d883cf04860cb44668753085107f62d888b9040608b411581f11d8e23640c183dd079e0fdc1c5839311ba2f7c1bc88ab11ee1d3c0fe834b06ca235c360836b0ece0aec3d641fd83e208b41138335063d04b62d883dd079e08b41148753025a1ff43fb81df03fa1eaa215c88f03e20f7416b8c4f08533b2446e442583e20f740118015084a223c05f84291d92313a214c8b9045631dc213c0b511c91096116822b03e23b1c46e83f71ab1108e82383e0881f04b41f388a487f71d341f38be7111507c602d822d04560fbc47d81f107f60ecc1d0818f117107c620788fb07de07c430385f50c0617f4211837b2215108e1b3834b040e20f43fd837d11ee1d341b588d6881f41a40f8440d87d20dac3fd43ef80b623721f1c37b063d0dc6116822906e2005a157c3dd045a08a41158d4f1ace0abc69541f180b607c446e42d3845a08a41158d19071634720f8c3dd119a0b4c0f8805b0c0e08b411385f50c0608a42fe822b11f623641fd874d1a422f5c6738d4b04860ae413188d707c621f43fe87f711de0fbc7f082070d7e442c3b788f887f70fec46e43ef87ba0f3c1168229045634846a58d6704860ae415b839511ae3f840ef81fd8d7607f21b1c359069a04a445741f180b60f74116822b03360e8c1d081f10dca06040f0818f06c624544688909128a232c169834d07de10342ab857b124d103641f87ff1cd2175c4a343ef86c623440f8890907ba090c02d891505a608b411382290456110c6908cd91a323474324809f0f860c546584363845a08ac1d0818f1172016c1b183b311b90d8e1b181f111ad0d8e116822b0742063c1d186e50336016c1ee8bb511ba233447888b9069a15f41b141f1845a08a411583a307421cdc84f405b83e2016a1b6c22d04520db41a183410e5e078c1f7405b803a0054466805b02b2023c1ff405b8c0e17d430185fd00b6442a204c74b0b950f0e00e80150785101643e890680b71ca402d4403803a089c11480151dca339c690808f04ca30e21bccf7706f1016e116822717be016c4604379845a089c1bc8729063e1ac484a44019d82005c45a43ff844e08a4135432b845a08a409d832b11ae0d9c1a0432d872e0cac1968882866f0eac19b43f582263cbc1fa43fd82520c7a1fdc3af11b10fde45c83ad11b10fd6451819b11250f7e1d783e687bb234c1edc229045621ca014c5b3030a07fc01443c3a1f2023a01bc57d006d0cd635a83c317be42520cdc19b06690ede116822b077a3b1a1c7c75305b23d9a1c0c70b0e3e1c22110c2211f950dae3608f3c86c71d3483c83e286c310e46c1433b993237b40d18cca866b08b411586ff0751080610081ff11290ca6101858709ca02d43e7417d801207cc06b80db02fa1b840bc42e782be30f2159c381051d09b62bf850a846b1d4c60a41018d860402119c585035908c62d7827a8443390427c421f8d961d7c37141f58792061482441bf8e963bd209cc6c1027106ee36083510dbd06b608989af1da904e61ab912482671ba4107826c82231d3c1ae8fae820313ac38e40ff89ae) (q (ReplayFast.packedGroup 6 0xcae0c9802a8647314c4c38d9085ef08f433242e583ca3c7216ac75d1cbd0b167f88e6d19c90afe08e812b06690a1e14f81971e6e0b3213fc61b067108662c6838082bf08640a6817880ff118413f891a80630164143845b02be00c403f41dd8dd20ec40ee41a986ce10d2038c1a900e10ace0d48886839f06a40e740078352001a154c1a905c9046e0d4811a84f706a4376426d835215d2132c1a91c65098e0d48ff4848706a460f41b5835206d2118c1a90e8907e60d481f8844f0d2c4328baf1881086e1ad871a840306a4038844883ff263c5b2898909be2de20fac67907f904ee4248787027506be09a82c483531d043998686833729cc2b88a6c830b0064049415b8ae616245bb4033806621720acc1f1027e0904855826c825b1d2c628411fa142092c4e1823b047a053c214847c81e71b0c38e40ed9802135c41c884321d902fe2c280f880b71abc34f83fc806f227c04a402d81ae036c08f40298a5a1cea011c2f7060a41b200ec01d00520f7444782d50046005c1d588fb11b2066c1dd83b9117223741fd87f910aa00da00ec02907ba223c16a802304be005c1138229071200b40ce83c7003a01d403b81f507de0ddc121823119b100761ee8029111e0b540168015033a005c0118389078e097c00e822900b6090c616808f06ee0fe468f835511ed016e1ee8029111e0b540168015033a005c0118389078e097c00e822704520fbc46b815906ca023c721402d805a04b445c402d8052223c01683dd05aa01d403b805b04860fba02dc227045233640c2827a805b00a41ee888f05aa097c00e8229002a00b4616808f02b20fbc0c28442805b00a41ee888f05aa097c00e8227002a090c0168c2500b6023a016c02907ba090c447820b05aa097c00b83ab045a0074115801504c60f843fe805b011e30c461a83950059016e0ac83ee8047008c00b83c51171008e00b83c10402223c380805b0f12008c0ce8015017e00a412f838b07ba089c11480cf084e03b2016c3dd019e1e241e7822d0452090c13283ef11ae03cc43e802d1f1e23ba076cc671e1a31c202dc02904be0e2c3fe888f002e0eac02d8bff07c20d341f74029911e005c15483c511722334014801705520f041db83c500b607fc10d83dd019e0eac30385f50c0617f446c818301da1f243f787fd07ce0f8438f87210ea20e6c15f88f906460dc446b40ed876e23640c1801707820f140ff8023002a02fc00b83ab0c0e17d430185fd01da441c3a985d111c903b63ab84270f121e841ee80cf002e0eac1e781af035203b41b1856b03be17540ad8219115507fe10581ff117d0aa601488fa84370f7416b805b802e0fdc46e4029919a0f74014888f05ae016c46e412d825a005a014c21b0e0200a41598899055222543a68017075622942078585041e1fe442a8b2507e90aa67ae802884371c0401488e50552086c159c59520290aa6380859500521d94724421b91ba005c1d5821b11e508fe3388686843713942c28ef683eb22ac03b88cc82770834078402991d2223c01484d911c9016e1ba9068807f04fc0a084828053223c02d803f005204ec47988b90336005c1d583dd0ae6237416b8ef68277016c09d419b91b2066c478413b802e0ee446c405b807e00a409d838b111e0f741e7822d044e08a406782d7117223a447988dd03fe060c2db82b306fe23dc455874f1fe2396c02d413b807e00a4447813b11e63cec45c413b805223cc09d83f7002d00fe00b83bf007e00a446e88f3002e0eac5f2413b802e0eac5f288dc807f0f74154823f111d00a624f803f004607d4301848d133a0f741e7888f1172239447880cf027600a20fac763002e0f74447809d05ae1a1410d88dc807f089c11481f5007e0f0c135888c807f127c84781f5002e0f1c0cd803e83eb0ffc1ee81f5047f0b5c46e41f5893e08fc1ff8017078e066c1ee80cf045a08a41b68d231ad223c445c88fb11ba0cac0ff81f4847f0ffc1e18379044e08a411f88cc87ff423c1e183ff119900fe1ee88991116226c45388a31ea200fa24fc2a9111e239447488dd093e168447d449f87ba0b5c00b83ab0e9a31541f387fd0ff2209c42a8c071e9223c425184a10336044c46c42a9877e005a038c071130502be0578657055103f612080fd0c65126e06d802a8923083455d448b809a030a243c5290a1d120e3de826688ff18fc2ec863c839f18b447140098012073a172c00905c90ce60048338873b00241ce432580120c9223ec0091f1111ee00486e083b300240ec41f7801207da23cc009090511de00486f6832b00240ca4475801214320ccc0090331048e004812288e700247ac446b80121b12229c0091c9d046e004811a86670024199445180122bb221cc0091bb910d60048834885f0024289442d80123f02215c0091e55047e004811e8853002433b442580123b82211c0091d85101600488708807002433d440180121bc20a4c0090291051e004814682a300240a8402b801200aa1fec0090c110fde1e088fa87df181c2fa86030bfa235c885822d04520da476043e98d9241820d6c74d03590aee10582ba87bf1d341ef4037876600da01fc579007d044e3a6811287c7135467043978ea627021c9c6730f150e463089036871f083c255438d8b7215120a7c14f0a410e2e62783dc86f32ed41ee42e38cea0b8a1b6c02d17b5) (ReplayFast.packedGroup 6 0x9ce3a789ca8427022c042801d005505fe3318661003a0ff207bc3cd01ed023e890842c8073165c75c86830ca602542cb801d0072084c023861b083e023c03280630876019c722905509920f0c3b1817f04e606621e1c4870785132600e869d0011121e2ef80b91479084e109817f0b2e084c79886710e86027408b862f0d06194c1e1ca4715c625a447f8ada8427084c00e86830b3e084c00e853b0d05084e341801d04261a8c28642138426121c7a2809d022e0f0c7a2809d0a8639cc1c685971ebe00e41c386830ca6175c2ee81e1077e2ac45238abf15ce0ebc6fd4487842600e41a584870ce2027408b8590890f0f0c1098039070e150c3418653090e28f408b8095089e1752243c4fb05d202a21e1c21300721a0c3178f450d0e1d5c7fc83c31056121c1a58590892325e42488b28890f176404a42138d06165c00e90550ce21a1c3ab85e28073150c34186530b2e025401c8047076e023c03280630876019c1a390551c8a04141098f31013a177c2904213908228f42438a468073150c34186530b2e01d400e803907a21d941f98e751e62001c0f182130ce219bc3178743068e041426483250a75132626484f280731a0c3298095089e165c00e85e10ce219cc3178743147a00e408b805b139d17863418095003a1a1c3ab875d08ce00042f185e1139e35da2f1cff91772225a2c8ca4715c625a455f8adb09be0b6616c82348a43041452344c98b22045c290827514a225545278a4913de1d3c26445e18aae1642249cdc51b96124c6e7409f9b2635346cf8d99013e34922efcc811b3e12646cc45dd8bae078c1a4862f1e8913ce4ab8ba509e5121e2438d728bb7324c24c8dca8bb3119c000811685db0bb418f459780222202297c59715950aa644e82a90a5d17566758e4b1b15155e2ab8eb48443139c1104185802206122e8ccf51236370a13cc2791ba5121e6b8849918f10d8e2b4848706c517262b4852506c516f617783a085e30bc41d1415182a2152220ec5c1145e10742c08583144d16ee56b8abd06a22a7a212c6630eae109420085bc80073ef47c980028b73271457f835d159116de5dc81988a3f1d5c39a82290a3d12ae25582308b6b427455545738ae607c22d9c4e1148d168e2d189c48b5f438455645a596060ebc55c45778aee26da2d1c9b71392429c4cd459f8d36143207cc9b7138a15dc07c459b801626e454f881115a915d62ba8ac888d711ac38682308aa3153c57943278b3615442a783268b3b43cc566459b8aa23d4c19345618ac226da2cac3b31eb515f61ac834d136503e62be859501f10ec61d88aac8b2f28341d98b02875b0eb481845959376135c4de457d939216144dd457793920ebc4da45759a862c022b9c3af156d159e09081310055158e3a8874d160515864e483b31335157e56c83b313fd1576095811d0055155e2ab8acb06b2271a2abc35b06be26da25dc4730975155652189a7069e28fa119ca4f1486291c520874b0465016e336866f00b503f639a80fc8aa72af47ad8ad4864f2c044e28aff15e60c9c505455195922b2c4db8acd21aa2b0a2a7d0e915b915364dd8abf15be2b9410388fc829307ac05881488a8b186435c453d832a42c2290c5a50a4231a229dcbb900131864004452f878e14b61749104844f089c613452b86ba1672294c0190899115e13686b88017438c0058df908ae381a291c6d10c6d127e368849e8a431694635403998f235cc6bd8d6f020a00e468f4495892a367a279ca71135a295c7d68a6e892b366424a8daa87530f1c17483a889770d541e34431887e00aa04fc649013d0be61e382f909e5027e04f84bb0fd610c228fc25309a9144e6d6845d1b151356330866308021352287cff9212d045e08b8d8a8a1b1d5c33181988a0304fc3f28fbc853b07cc14e44fd8aee0f1a27dcf971c8912d625a83c689ef1cd4118446187521be423044f5824a00aa100c735040113c63ab84f104610e6e1478067051e418439f839a812f165c04b44f38dfe41aa21cc7570d010c0618083a9032e064c21c41d98cda0762278c1cf08961b3421244ef9dbe0972038c071089513b620d845482c31b040b042a5854a079487285f704c913ae0f282bf103113562248230896f0f5c16582cd00d612da1a4c34705f20d22269c75504c5133e1068e2e8993034419444b781fa096a25ac2f9075112ce32686f907f912ae2de86d107f9129e12783fc893f10f431b449189be2c9a246c20d09221c9432f44838412252a076c58501d9118637e83fc88931b4c36783fc888711dc0ca8566815302a416544358ca20ff2213c70f0e2a08c2087c09d03dd024e339810e8037006c049410f8096043a207c211038507e639a81f887ff199437783fc87f7204c039845487f341147ed41f5874e1bf40fa43f7802e07b40f2845303850fd63ab887e87df0a840fac017047a07d21f3c13f041a21b47de41c783da07940e3404d809a0f86339810e837306f40dc81f887bb00d433241698c3205a21e9c61b0cc90f3e388826c84e709cc1c343c5809a3c6a1e1c28b1e0d00e6314860f1ffe00e200fc85d0f72007a1e0c3671ff50efe73983a6876f1d74822868687371d7474f84bd072b03f412e438b84f6030a1c4d0610c3211aa1c0c47303f10de61e982ef04f600aa1b8c4770ac10db632184c886c711dc2b34355832e))) (q (ReplayFast.packedGroup 6 0x2a8484e8ae2853f42744b9416d803a18640b6873d0ce219bc211869508de00e474e814482db0984237803908ce00040b64173853e02a20b6c3770112020c0b9830f05fe0c541898619089e00747fc8bb90cca05b41158897022e0b0c0838dc708e914a63ab845791861a1a0b8c1710071075e4b6895312c225dc4ba81d7129105b60b9873502d90f2e30c845684f30f2c52342758a5209d413c45299b4633a413e8d728a471cf416640fd81fa097228bc24f051d13866d68d250c5240320adc15b1f6e289451d8579146d13564618f3089572c1c16b809881c7038c28b84e0886b14c480843ef88c602c21eac3d507dd056e0ad84aa823f0f6c08f42a583da0a92163c655058d0da61b38368845708ac21a436b86ae0daa1fdc44f07f511de23b85c887df1d5c26a400980121a0a1bcc22d06f107d61f781f48647113c19141f78c3207da157c74f055d069e28c81a7034a3182290c2cf015207b475744f399d2315c6c4433b867613ca28cccc31b7a068c645451781d2039c610414982920d12286c57b14150b1e16390e482db05b4044838a89c70cd4214c429059912e6044808300550e8e39783a2896712cc1d344ab8b1e12e2058c18d0161042e34c810b085d036e4158b2b01b510be22f842f10250cee255833a89c330fc0728c82804b35346c08d991ad600946d344df80861462223c45f09a106560ca832c87e3377c1f88cfe882f105c68743c39e4a143217acffb00db39ac0364127824e036406e844685930f0c17a82c880db01b403985ed210512e65bd857b173512de39a8006895706940d38c6285930cd4164413b8276170a071cda1194a038c62c449b85fa22221dec3bd123614ec6f043bd877a3402248ccbf1b4e145c6c5447f9b16246c67543c187822caa12cceff1ca23fea06dc4cd0996036c12c406d9cd601cc1e1806d0591118e0f681e5038502ae055905488bf035c24d444180d6134220bc91b1bfd0e8621783a087e7134406b848e8743110429142f18e5e0fca168c01705e20e8421482d087e71cdc39e84aa879f207425c43bd9a26338c686802519dd0e8e39b873d0e7e12aa1b4c36900710d8e293886286a70ba4296873707450d3e5778ac1075e2aca1a3c5850ade2cf41ae8b9c865b11dc2b4430192e602d45054187830e27e2173c2731b1e31ea158c4e109c625ca13dc27b1cb909ce42c8ace84db0b8c2944263962a0d3c599425586ae0d745874227a22226e210fca0b12a6137c501407f987633a46d1807f1b11086652285b3149d085e14a8032839f19c4534414983e605220e2c96512ea0d744a4412383ca048c0e2417f879e1c340e7817e841f0c041e3419f93fa02d44b241839652277c5bc414795c62b6c26f896881330264248407d85623712019c1830d0600cc3b1801d028e087c7f290451d3e1b8c1c4861904da1b1c364864f0ca219841f984b7147a01f474b817b033e14d41b181290b5501f603e8353186d051e01990f9028d06d60278ea8828f00cc1f98147030700cc87c846f13aa089c4d380330d063d14819809d0a660b9a0a3c07d0aae3112095c09d1aed02de30d8416814b01cc1a34033806605ec08682630d06196410b80a50636293c5218753041e1aac529812913de0ecc2c480b7065a29341848889148102961318a51149e1a0c32c803302f604340da89ef014a0eac22f8a4b04e63b3c422818310aa290410c83bd14a50296131895514a2085c5218a4f119a1a0c019828502f6043474b89ef025e292c2c18273108a213c3cf87ff025604747688a410cf2118c51e85211cde0a1c052802b0f2209540bf814688c739a45f3835114a6316c51f445fa22e00ca205c0510fd9029614280a502f506d68938032828f293c4aa89ef1486291c52980b507661f9a052c22b009202947f381470369085e10b8032850b079471e4263806615540bd4033850a1b5c3ae90451d3e098c019840b06a500ce622807d089e00cc4ea846e8067089c01942858816155c6228d771bb20a14527847f12a9102e060867f08160ee422f822713aa11bc03e8c45187a0a0c62e445f949e27bc52981dd14810b9e6bb82e71979111660e8a971ae50d1e6158445144618c41a3445d9046117c62e845d1899117e231845f1c0d16461dc867e8afb1884740455f965611b2168c1ed05a1155618e822689eb04dc27a447f9b9e139452340339bb2311467b803308fd105e2988416865710bc265429f87460e9414f832a8133026427284d712f5026604c897c896b12ec25a453b9b66380c6fe80251ab500ee01d8b2a813f125404f45219c8a28f2286c50d1a1d09d614182751a2105960b282091dd5144e2ef809e84f309e467a450d98ae37fa257cceb18ae362a24bc513092e14346424497895e125c63e451398fe365c2518da48a1b12646ce44a1994638542508e2089f7157c55e44f39bda32940d08cd4843b08747d044c99952068466b435386a61552243c5131b3d0d4e2be8a9d06a626da235c75508d511f66738c571afd11d66738e4b1afd09fe1ed827e823f0d9c08f417d83ca05f2228c7490ef10ce61ed8338873b0f6c1ce42c3802e11d208dc2110235076633781d8854b0b0c152415b8b0e056a0ddc7510375008e34b802285bb1d4416e442d9fba11f2201c6d508a10f0e1ed840285e31be41784203840621da143c0d5050d) (q (ReplayFast.packedGroup 6 0x7a44f7407b80f601e602d823f13fa0d7402d8a0b12a60164507874b0412172c04d8235108e27bc16b886913ee047c03c407b80b608fc01783d10eca08c4372805b1416254c03d80bb13dd01ee02d8a0b00b2283c3a582090b96210c41c807706be42b45c389f903aa034c72884ff09d201ea069c059141e016c5058209140a2aec1b283ab07d901ee5048fb71c8d01e60dd89f880b3016c505895300f601e44fe809b00b227ba04dc35905b1016602c809a819b0f5c7ed86610cc611aa02cc07b00b6282c03c89fd072e213c3ff884710d21d4c4a9802f11720d7467281110576281c4fb83d707ea1984331842505e2093c02c40bb8276280203cc0791d9227ba03cc07b00f2026e3558a0c80f7016c11f407992a6016c505875b07b242b44fc8c0b06ca0fb202dc02f1e89016612182aa805f027401789ff00b6283402c86710ce6254c50189f700f6266c03c820510f21e143c18797106e207c111909b0cd627e48518a0680f701ec87a8a0a80f719cc4fb86711406254c02c805b141a00bc4ff809d0cce1cf43a78fc9179e211c421807b10d21f1c40f89ef109a19ac1bf824108b627f45fd818680b300bc4ff80590ce2280a02cc4dd12a500be04e87310e7a22e402c86710cda19bc87c8a0b043e00bc50681d920c228141a58383064a026c28589fc805f016433890f9043e282c501895301a20274106838d005e03c204dc56b0ba6107202cc99b00b219b404d873d0176280406280cd0b26283c0698a070bae078c0b485490ab2156a069c74912a6081402c809d0a5627f484789ef06be01dc54440cd8ce2280c4a98a0109b2282424480cc8177266c02c87310b9d016602c809b80b6283202cca0b013a19c4339834f1406034c4fb402f813a08341c68879005e03443a785b10cce22ec45b8a87104a210c04d87c7103e13042108059021e266c162807713fa27bc09d80bb0efa1eec3b4813d02860d5c07b80de828727bc04e866713f2099c240884d13ed043e5438847106e026c017873d117622dc7aa8395140e281435f810f0176050c3be410f950e210c3e3809d0cce1cf42bf810f13fa086c11a83510ce627bc4fc89f71efa2fea1caca87109e1ffc500810f13fa173425f89ee871b1e1c4248a86869f19c410f405b9172016a069c9530e9e0b145438bcf13fa210c03a80770f8e27bc06983751ead08fe505834f1401043e3b28bdf141e043c772413b86ea3b24507867f021f1d3c2c28953041a0d3c219884510aa0e3408786590e9e1d9409d8e5f13ed04ee106834f0866210c40f80cf0276128c7a4823f1405043e32c810e871b0eac7ec83b913f50d3e272895286471d3c3a58b0283fb07f42e3430da2420d0c34b83fc812b025401942e7869600ca15cc0390065079e72885490a463fea0b6c10709bd007e328861d07b9006604e8241003206c456a8a9f15ae26e441583e32139006622a83fb03ce3fea003c313003e001c00c837506ce097c1a5801d052205b433886870eae3fe45dc81d1112e20aa139c30d093507467fd844104b905b66c883e318fe13cc7738ecc80330df41b3837b06960274343875708ba2b545678a9f15ae26e456c86c10571001e00f837506ce39cc2a18763071a08c4003809d0ce20c8c00c830b05f60bdc0e885a105cd00661488395003209ca00fc37b1dc6007c33087570cc61a1c14d834e803f0f0c145837b13da01d41ba837d06ce097c7fc84c91d4e3e140b681b1003d05b6243816d05620b02264cbb91ff20f0c00e84c9112e2fe2264c37b1dc627b412f83e320aa132408b8c5309e513261bd83e300ea0d9c1a5809d0d0e1d1c2cd43c386f63b8c73985430ec608c404e834f8ce20c8c139d055022e2b3a110c3e30785006e009801a82db06240d890b702da3eb4179416d95062a74110896081ff314c13940ed81fe05b4160834f01da15bc2bc8b0089670f341e48b0c84e709cc6404239847227ba256c6110c81068e0d18fb90991068e6668c9b034637c2010c02105de2faa24fca0b17ca27f2241cad7153e2af40f889b888c3161c1e743b187622b3222bc509005510ae2158178851b20e4146441d883a160c2c08a0e82c32a7c55e8ad713fe058456c441d960216345054265802e12ca0bac73502ea298c13243778aa210741bb8ae2882f0c1423043cf95f6143457143bd879e21121c7c38f09050c3e1c7830f040a25f2187c38f0906274a180cae714022ac40ee8ae2851b2ab45608c01158d03b6160816d051a2a6454a80ed15090a3616b85ae82db2b1c16b8a92820f05b4237828d020e0a2c12f844f003f33ac6c5801f09c105ce010850302a1041e04e86870eae12b40b6846f013a1a1c1808f6d0516127c7a28f311ce60a34045808504be113c00e861905fe0c3c35283fd045605cc44b81070a2a105c1de84ab09fe03fa180c46f08ce0c040b6808508ae14a4256c619177212b2180c30102da11bc042852908cd11fe3ae8456860305b4237808508ce230c73984d50a2a0a34045828b04be113c00e82ff061e1a94180847f0c3200747fc86650582113444b82e30186146a0dec0c5037a0e2a29dc24b1f0914d62b78afc89070834241447586260a4218ac315137503fe4b1895f12d625c44b980ff12d10c0616780d902e50a7e4b08975053e25220cfc301033e02fc4bb43778a9e162c580431595ca) (ReplayFast.packedGroup 6 0x66e39a842680e31cd4038413d8e6a13c2093c735056502ae144801e80f300bc010c3ad07610036010822506fa08a40a580ab044a0034120807900420dec18a40ab844a08a4006824f12d2008401a868302962ee4571814309ce0374567827f020d003604e826104523e14006814b02862b8c04e82cb004202ac57282d50ca20752055c02100f22a84112837b062643644dd400d8452027416780d90596008411280ab0d06194433283130c360a440068006815700d4114407980f200860108fe90451008611282290042047c550402195ca00844dd80b9157e0d743a88969044a08a409f822115c626c4628814301d22b3c735813d1b5210842a6407986ce0892036c6a30d660ff2010c22504960a5c11480350452052c112808d159e25a4114808107b6008403c824b0d0642a4043837f15c6139c03686510712099a036c225011a2b3c12582290d0642a478a837f00da3fa40934021844a08a412586832152021c046837f0042037419a80ab04420f8c7f48e73006a057441d819b098e3742110c14b0451008687c8020824f131c47a4021845208943418e6f010e3c6c12590a9051e19cc2a182250452093c0468f15010e02041ed8127029a152c74e8ea7004220ac2428456824f0894114824f04be049c088800b0d120882134c73504220e02133cabf1e36131c5718ae71eb616541d58257005d092e112822904960a2412ac01f0d05092e1128229052a092c0498229044a3fa41bf8969098e1112112c2250eca3bbc114c27904520b047648ae684530b041148279211e2b8a114c2790b821c0416090bb04520c02123cf21048e0952131c7350715096e239872684af084416142559bc609ac12b828304a9095e12b8de304d630bc134825484af378c135828104ab0c4c6ca42439ff6394476e423f882e0f1a09ecfa1015e04f211cc465020d08d605a8587077a1712118c23104aa26fa118c26313c9041612f862f020908b6062800682e7041c003415782ae2912009c01302e50246023809084530dd42c84193832616f2111c30f0b820e3a10fc25b0bf208a42f6842904ad0526890814884370f6c271420586ae1402085c22d021507a639a827a82ff1d5c0bf41d981660b4a0eac3d3020d069e017908712a906860d38519192a068466341b99ada361413e8ce6829f186c81d400d9352010400640b78aba3e4203fc375052900de01b829480df0b9419c406b808241f2003c735000d019605b837d06ea0d9c1bd85150e6a001c032806b029e0f840258291018a1664738882b00320f8c03f406593523fdc0318065037101ae05b84750e6a001c0ea87351fbe01ac03781b883ab1ad42878474834b050c6cf407b839601ea0d1c33b005d066e01783cf08c239e20c5cedd0685054e0a98340830f3da408341198c22406c820403d834a147401e81191d2a104204dc9a900ce026a0a7c5430ec639cc339823082971d8c777414784220074207818b09723a6a0a1c147028625cc26b896a828713642728aea82830504540857914dd05062b7819a827b132c16384cc82770f341e48a9c8237002c753845c82233bfc7d081d0821f0fcc839410183fe02641ad8cdc81ef19341ff40f39c9a12fc4e640f18c463fb206fc28b0071034e1b48bba812301a42328090819f18448058c48819b132c40984651e1502ee0b9843081370a3c01c407b86c200ba03cc16b023501de14b803280b7072c02cc1a3005d008633e882b1f320b3200fc01f0ce602a200fc021008a007c1858216803f008402282170c3a0bec00f82d0804319cc30e82c90ca23aa421681930042418c17b402f805e016c505402f8b8208fc02c899b005e07ec4fe402f80ee27e44a9820d00f2283c204884f0ffe211c43488370b8200bc170823507be27bc1a889fb141a1ac404d86c900f6281a017c9f9005e06ec506402f87b208e44fc8a0f0b8200bc7ed865901361b245038a010b0a06b44fd86b100f5026e02c8385133501de02c899b12a6083403c8a0f0812213c3ff802f017627f404d8a0d06e61b2c03b823905ae3dcc4fb409b817627f402c899b12a6083403c8a0f0812213c3ff88430f8e17042e689ef06de026c06689f705ae033c1ef89fb06a6131414c8241057903361b7824b0726053c27580870669026e02c899b06de27f40a5895307560f1c24f82e905ae026c1a040bb80b20c0c4cd407980b2266c0668079060627f203cc0cd017627bc4a9839705b2210c1ad883900f22832066c0bb13de01644cd895313f22f7c4fe834d05b102ee02c899b06fe27f4066823506960e5c42487870eae254c01786ab141a0d444fc80bb13ee13e403a86810a3e0a5205dc6ab141a01644cd837f017627f2066c05913360dfc4fe8397109e1ffc42387e30eae254c106802f11720b5c4fb80cd141a1a043308663017622b41d580d30746112450389f91ef63f1c16f82410a41034e1eb87570462090c200824f055502ee1a8811f13f1026e12589f680f72814079810109d2231c504407980b2266c76b802f09a61aa437a86f3140a27ec50485110ada21848128a0680ef27f402c899b12a6283c1ef852d13f5016602c8a0d005e29ea02cc05b047e254c5058059141e01e4503814100ee27bc03d835d017627f203dc74b0412446a03bc07706be2e1a03cc05b047e01ec36a89f912a6016c5058079215a)))) (q (q (ReplayFast.packedGroup 6 0x9ac0a08daa80fb01440b8846c80a30074083861b029e3fe401483712066415c227807d02b601442368b6b10e6052404f4051803a041c30d814f00522ee439d9057062201447cf8125014310bc10d824280fb0644083406b816a00ba020c68301ce37140358dd91b9e0394622860b01d2324c020807d19ee032414480ab1aee097c69a8f9d0142038203ec22f0246039c6e2806b1caa097c03e40e981d2394c6e740e78256039c6e78f450285048e0008d7681cf19c40748dcf1aee039c6498a69091503a6341865901d237143058d77013a3cc43438e7312ca1d8c3ab8973029e048c4bb802f02ee15ac0d68f5320ae0e644b141779bae3c042b8897081d30784035c4071b9e03946228493095201ac64940e58d0601d46e780e901ca11bc0bb85db03c105de0a786b5139a01da072cdcf01d2324c07280751846259a074c0e91aed05a60e7814281d301d46118dcf01d202744b3846f00e2122c534814282af01041bc4141828229b41378a7e82a73fb42f68ff280e3186403887590e2e173a0a4c107018a00bc04e814f06963cc485b814901c6048a0a4c00d013a08e426581430941048e0d589648227161429a410383da048a07ec0bf138903d60be8b4c80df1c4427b400181720002002c3af017d00063418a3d006a3fe40008a3d000a055c0a582b1001900160008a3d003a027403783d5000a053c0a580d39056050a002c107000901be0008a3d029608740a14005800a1d8c396872f000228f40a1821d1d4620ac81e84da800328f404e8e73029629ec01a8001007200cc01c8313070e30a45218a51134e09145278f4b22463c7a000c683147a00d451e806f02960002037cbb91ff2003451e80d3062606d430e806e81a728f40a5809d0d0e1d1c2a186591852290c4aa8a4f14a6082c2c28433108a21540898a410a5a1c0c30c822a80030274343874703f628f40008fa10ca601d47fc800d0cb2034c4aa8a49149e03d40688329025200ba069c27701a609d207ac9551492293c52980d106521614169802f046602cc10889988187068401740c180f2065c33c83fd05463d02053c4ed052d026672b844d0c62062a038c763003a16dc3414025843e0d2c06084c3043e07fc012813501e90096341802501fa0c141dd8177069601c41478253023e00740ff8f351772225c1478253052e097c2a18345029207cc0458047169a046c28d8266804b0d2c0bb8071052e01040618025069601c40bb82971e8a03f40db811f03820c141dd828f04a6087c06081ff033a029c341801d0c322ee433281f70d720b8c04c8189001a42dc0e28143150e4324421834706ba0a3204cc5150132097c6b4818d197612b46d140fd82ee0d2c038828f04a2094c14b811f004a030400e81ff063e0bb419f82e9067a03f4020847303523d140de86830c3219940fb82e30205026624a80988207050c6f580ed1b3d03f61a5807102ee0a3c1768253003a03f444b868281fb072c1a5817700e20c7c174811f043e097c0ff80fd1e6a0a9c8178531020503f61a58071063e0bac0bb828f067e0bb414b821f04be030400e83ef0352084c0238d87020605dc1a5828f052e047c10f81ff0a8a18641b18259035d01c62a1801d069605dc10f830702a608ec239831910de03041a2834303c6094c12d828908de01c40058d86804b0094018c01d0d4a1adc211402582d219b43398177013a1ce4398873d003a0d2c012803102d219cc0bb821f013a1ce4398834b018207fc07e82310c4208ec7f781ba80630d2c00e8177043e1cf43988739013a19cc3368169004a19bc33881ff006215143414025863a048418d8309051e0a5c07e84db068a395c03382a71c6e403c23c802482d319b40b4868280630d2c39e8a21064217c434b869508060c344358d6b1b5a32f46c98da70b5a1f743ed877b0f6a00c41c88c3d14b233aa10fc01d043e09e42ff834b071109e600e8008843f0d2c1fc415384a2054a0f0c00d1aed01760f0805c830b087c1234179803a053473d8e9d02f201a40c2847a84df161453e4267801a12ba131c6b5177106be2278fed001500de0d7803684af01fc4b0415582aa15240f98b4c849726e456b8a9f213a2b52081c49d001a32046758daf06da366201ecd791ade35f46b28d75196e35b42588613020600f2058ce350162072c00b85668493007421142098082098a0ffc1ff0c321c44351801d033103f6147829700ce03f2043ceb1073e071c0434203866e1eb20efc33703bd07fe21c801d066506ee3918490835f01a414a4191826a1cea0c1c671028502660c1809903fe0d74548894c831b0a24674407f8e9e2524104813f06ae063403f8847032225dc748802f1dda1ad44b641918b8e15ac360865f040615c44b6802f12e206440d7407f831a1b041ab813f0e9e1e5c3f188691f6209241378075048201fc4aa418d92ca06ec4b2818d12ee1fec672809d04c106360c689710ae23b5442381bb90d206ea0c6c35704121b0432f896d031a1b041ab82090dfe258c1d7904a831b429c01785990322159451984e905ba25ba05bc01d016d05de01c82e682eb05d410b4089842205dc041808904c6095a0a3c40f031a051a114c7630d01018e108801d03e6018c06b842a810f0074043808104d1089614883c1052d06f639a81bc84431cd41e5417f8e6a05fa0eac7350849) (q (ReplayFast.packedGroup 6 0xd40008f310d0e091c3ab81a71d4a31ea01ac0d90abe03640838035029e034a06cc21907c603645dc8ff9003a091c44b80da81b30f8c338826080d701ac0cf40d5a04643e44d440cb83da079414e8126819317bc2ff864f0655030e0e580c2817f233c01c40bd84be0612056c129028d024e06581d908c5012e2fb826c80632b344b28aad0b3a133a00ac0c50d06024c1898ef10c3a021c018804b063a1a1c3ab87630d0641f4798801d20563fe45dc842f0286367c01e821102ea023400a40318062021e4ea8313015a031401ec025008100c606281ff06320274336873900960c74310857d060e092418980310d2a02f483e803d20a243e4026403d810e009401e40bd83fe1992059c0b3052d018e0318284815717f4055402788ca054a009c027002502d60f3854681673fa41cd40ad847a03ca055c5ed074101fe7f98eff042d019e024810680af00346cf404f80921a0a026c0251aed01264b4861b00923fb47268638809301c40068d9f028625a430d86710d0e1d5c332814f05c62fe424584650c7100ae35a814e802b046c0d84011813a1a1c000829700ea0a3c0338015013a004400b87470e5e1cb43ab875d0ec60134024811d02d605bc046802b036201cc205800a809342dc0c4880f021a0bcc024802f004a43a40b2404980923d3a026d0b7031204bc09a82f3005e0104024c4c306ba136c55681dd15990056000809d0022005c08f831d002a07940f9833501ba036415f80d508a607a4092810900923e44026828f006a145c152819300f2027c0278fe90441013e397815102890136343816d0eae00a6299802880930a5c39d8172802b186404e82cd006a415a008c137009a0d2c05c809d0002010c02480150022003c02783670aba159c34387570ec6075c1bb832701c601e413985a6809f0324026c043009e0a5c000402b88be00ac026881280ab193c198404d815a07e200ccbf907c5000e01a8055009a000c4e38aff12ea00041a583db013a2c0c00c8375159614bc2d28287031e0d9c18986870cf22aa4396898d027e3e94177812d0ca22b5c08382130c36129c1484055809a000c4e38aff069602740f7843915962c0c02a80bf001901561a58001013a10e458181ef1596165401783231cbe25d410685a5050e263416f82ef06ce0c4c554813f025a2b5c109800d052216141208fbb0865013600183ab00332bfc000834b06ea3d6c565400380020d2c156809d06ea0d9c189868704461d1c00183ab009a00644e28f5b136d01365538f5b15390066000825f02b202f456482db01ca427402b87cc8007027400086870eae0d9c1ba807f1c8a09040018aa7138a2b2407781f1009a15d2001c00106ce01fc7228241053e093c04e82cd0d0e1d5c396837504460d2c00c800301660f1434181071056092c0888e7103b603144d98a3320bd000e000807f1c8a0a2c127824d0482027416686870eae1cb4189836706ea0d2c1ed800313662a7455580ef0b2a0a84143802f0ace059c4c681cb07fa0bbc202856b00aa09fc20a80b501550066000836700fe3914120809d0d0e1d5c1ba834b003203a4077909d153a1654017804d85fe263200cc001051609041b3837513661a0c001804d2026041c00c407f813a000434387570e5a0dd41b3834b01ba03e403f80e704ad03e60f68241054a0e9c07c80ef81d203bc5538573159103be84e8a9d15360ebc7a540e98b6a2c02073c09d00021a1c3ab831306ce0a4403a807f01ce2aac7d689c881cf01fc0008313052201d406c81f303ca032c04e86870eae1cb41ba822306ce039c0748ff11f5a212454e878707660ebc077802f153602cc15b40e98e5a15842bb82b702ae2632073c07f00020c4c148807506ce0dd41a5825f013e123407289b701fa0fc2072cfad1e962a7203fc00106ce2a9c03f89c481c3130c02040df89f6154a064c37d000101fe0008375013a0c4c14886870ec61d5c85b8e4503ca07cc03f820907ed01fe56480010aea0562001c6c1013a1a1c3ab876306f60d2c00189c516023ef43f088672229000e04e86870eae1d8c1bd8375069601fc00185a307ce0aba001c37506f60274343875700fe1d8c111834b019216fc03a800320bd03261bd807f06ea0274343876304461d5c3a3834b10c600342b584e5213a27243609065037d02d61b3837d03fe02d45668ac9153a04e456540b5813a0d9c1be837b03fe0d2c00b8563016a03245538aab02662a6c0c78167188625841d383a5056e0b5c17e82ef03ca2a0c167824d0542093c06f840507fa187c02a40c9840e02740ff86c106d6211c76a8b0108a24454086886708c61f847de8feb216d02d6103809d03fe2aa457f813f1ea63b542d28847031e1e5c3f18163021a118c0c482cf0482310c7c0832e815704ec2b589bf15862a9457a82070e9a02ac05a81fd15e502d604e8af50d822b0c3a689bf040e08540e48af10dce05641b583af04062ad4774810d024204c41028241056a10b454740ab840e103204fc68300de3c5204bc1cb034501f6338843b17f2111c0a7864f021e14f4282809680df37ac038846500de050c35a814f17f101be20c8465089e011c6c08df31bca189c20f86231a0237cc1da811880a30114027817a805b00b414e403b8e1a01ba014c1070622186c0a7801d00523fe4819837100a2000403e82390076) (ReplayFast.packedGroup 6 0x186444b859920ae03dc0ae81950046011418f40118a863c9a004c007000600440198653012a363400d804300120fa400f861901f633b418f80211ee2008c7938631045500860038011000600cc04a8009003e06cc6c6804300be057c00085a900f5007e001801100660184034801d0e1a04f2004c003002200240194011803e3bfc008401f8006007c05286710d0e1d5c2a18a210a7612f4003801d00aa394472b86990c320ff432782e3169a042c0be823b044a02dc07d809b0a4e016a00fc01d003e18d477f807305ea19c432881d51279007e0088003052a00dc00e801f0bee193c753854301ea055200fc003051e007414a806100d239cc09e82f68023000c14a800980d2112c030817f1ff1001e003800300021c6400e85431b3e0ae483081fb0012091c30c90f9003a000c81e8bb919ba1ae40168b4c801300cc034863516560aa475940078e3200445dc801f0042000c0048c2b07d200bc04684c3000d008600e80030eca066430e828e8027150c0094009803e00447fc903d005e0234034844d118620ac5a68f31005207cc5dc801d000639cc147800900420134107401f80223fe481e802f0116119403480030a86007c226882b169a13bc06b808e803f00bc2a180111ff22ee4045801f002600c419a839c806310dc7fc846500d2000c27783050131007e001802f051202cc0754011805e000c0308f31003e00c477f801107d239442a18e9d01c100c6018801f805e0184034801d0006187411b8e730a8604f400f8ff900fd00be001802e803f000c00f8e9d006d00be18c8296803f14fc0178ff9003d00be001819b00c2085a00fc0030a7e150400e801f012a00cc0bc8ea703ca00ba00fc01d000600c418b8e73006e085c1bf808100a2017414e801f1d4e09a401484fc8063000c1474011803a000c31a8073002205f4017c1151699004603980110ce21a1c7398ee31e6214fc0cd8003094a13fc247882b169a3fec01481ed007a0ea2008c003052d0036006801d0c36000c03b804708ca004428380851612098c35a824920ae3fe4798831f097600f411f40118006003403b8543008e186c01c80cb01063c440088105017a00ec82b4011800601dc0008d9f08ca011c0658bf300e23372006cf15000601da002c001000a000c3414005817206c408f80050d5616ec0204005817206c433980050452047c55e8ad91ff21d340068215005e0eac1d78aaf031e07d414b801101aa2662017c0b90362047c54f90f9137204fc113821512ce3d8456880d1157a082c339822909660f943fd87fd0fc6077c0c08201005e02a412084831f8e22cc569402f84be0eec0fa8dbf1b76004467880cf199900367f48160800b00144b38ad5001a13940174005800a059c0c783bb017206c455e896715aa2b643a6800d09ca16143418ff903ea0a5c008807501260e72002c00d006202e40d8811f1fd22af42dd8ad515b200145574031817206c47518ce0805f02e40d88fe9023e16ec06f402b800600ca00bc1ff0c320eac00b80031ff2408c75083b71ed6110c1348f0f022616e200cc087005627343118019211208dc7f6844f009e125c35a90570a2500ae4e6802b0d05006600c809d0626101c05c80310d0629ec7a286870cb2008411190b70eae01040f9814f004a07145a6802f095608d402b40318c4608dc12a402185e606242a18041017e408200cc9d5011a03c2007c6b520ad001e0208003800607fc01a80071f3a415c30d8172800f003c0ff8bb9000e186c1248ff9003a03dc33280490626000c01a834b06f60df41ba836704e23d1400c8021007e00c40d2403f8006007401a81d11f3e0322018c44f04be0bcc0c490b704ae139407782411f3e0a4403a8f23007e383200cc035001e07fc5dc80070c3609247a28ff9003a03dc13883750cca053c001834b0cb2422c0c3848b01460b8c23b81691b3e03b400c90b6800f0c4c0ff8ff9000600d4083803106f60d9c00389a904ba0a42018d023004100667ad80308007003c01a80030032037475181670739000e01a837d06f6052c0a180031b3d019630d90571cd500a632880af21ca2d32010c035000e186c803803506260dec00390750522186c1b3800f03fe00747fc8bb91e0a415c12e824900ca040c1664019849e3e12007c035001e006435a8f050459006606280350032003c00340198a8600643b184b707a5006601a836706ea053c189800f2116186c78a80491e0a415c0e6829100ca0bd400c806a801f00d41ba8107001e0c4c30d80351ce600a414880850116415c00e84b5005e007404f802106aa0efa014c03506ce00d40338f450516041c00780291ce6053c062861b003a012482b8bb900fa0284035846d01a63fea035c34b012e01ac17c815a8143104c0ae8525014211b2035c097194a0eac035407d801e041c30d866500ce29ec8174067820e003c30d8470801f041c189861b006a1ad43ab841f001e022c14886871dde14da02ac5f904a602aa01ac0710002367c02a803501b2041c30d8cdd0ce2150c0ff8a7b1e6200a40a78665019a2d3406d82e3070e07b40f281f309160d240e1405581b2041c0ff82470286053c06d403581b200d4083861b00ce031400081830a860154798819b20ae0be40ad85a9190612646cd403581b2041c30d801d030600d411c8047161201f40a14035818a))) (q (ReplayFast.packedGroup 4 0x40098009000e000c0078011002a02b401e401594d23ae2008c0090036003e7fc8003001e0042000c00f000600547fc800100233b74008844c80031864004800f002a007c0138543087611fc00380030cfe3fe4062844f20ae1994327804b169a07b41328079004200043298117037211f2010c003011a022c04780e0803f002400dc543001e007400180330c320a5c23782950cca014c0328ffb009606a200ac2610027003c001867111863b74008c069042d003e004801d087a003c330806c801f000c1f48bb90a8a003c09a8619001210dc007800700e210f421f8003003a13d433f801d0182050c6f5400f801210dc00183e900e2001c008800f07d605342838089018a16a40618101012d003e0088071000e003c06285a900b1003e30c800f0072002482b800f01221454038844f0006097c0458013002a3ae401281690ba1004e004801d000e10dc008907307de150c05d400f802200245dc8619001e006c00f80210026104c10d4021800e000c0048437006618645dc801f20e610fc1f481d3086a02c412180150525007e23780088037001c001803300220fa403880c50b520a5c33f80c310de130a008c009087e10f40018007003a3dc427f80110036186400786650c9e0cb40f581ed016a085a00dcbb900e2007400180910a72) (q (ReplayFast.packedGroup 3 0x600180010ce22fe43438757029e119a001c001000600243388bf909a21a1c3ab814f0016001400680c501fd0036031803c8013003481985430ec612dc38b83d30012001478180c5000203fa006c3e3000d0026003800100163c5422c40078c32001c330829b1b3d001e30c8007001e000400e800908ce2c240a78ff920ae011c40a8531001a03dc182806f012e031c062839f038e000c02080171c4100260088008800f003c000801908ce001a008c44f001e000478a800a801f0004001800f089e029c015400f800600cc0078003052e106c000846c801f00042348009800a367a003c0011b3e002c002400183fe) (ReplayFast.packedGroup 0 0xd06000400380710285))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22632 : (runProg 6 (evenMask 217) (s22632,get4 s22632 0) p22632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h22 h44 h72 h86 h88 h90 h102 h104 h108 h116 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z7751 u104 104) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z987,Z5309,Z987,Z987⟩,⟨Z1897,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1897,Z1897⟩,(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩,⟨⟨(R u1 Z424 1),Z4354,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1319 90),(R (R Z5414 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2112,(R (R Z7243 u44 44) u108 108),Z2112,Z2112⟩,Z3177⟩,⟨⟨Z618,(R Z4863 u72 72),Z618,Z618⟩,⟨Z1438,Z5827,Z1438,Z1438⟩,⟨Z2360,(R (R (R Z7517 u44 44) u88 88) u108 108),Z2360,Z2360⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,Z6727,Z1765,Z1765⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1064,Z1064⟩,⟨Z1933,(R (R Z7011 u44 44) u108 108),Z1933,Z1933⟩,(R u122 Z2997 122)⟩,⟨⟨(R u90 Z491 90),(R Z4606 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1341,Z5710,Z1341,Z1341⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z7309 u88 88),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,(R u63 Z3234 63)⟩,⟨⟨Z688,Z4913,Z688,Z688⟩,⟨Z1494,Z5947,Z1494,Z1494⟩,⟨Z2390,(R (R Z7548 u88 88) u104 104),Z2390,Z2390⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R Z5196 u22 22) u86 86),Z917,Z917⟩,⟨Z1808,(R (R Z6803 u88 88) u116 116),Z1808,Z1808⟩,Z2700⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4150,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1155,(R (R Z5365 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2002,(R (R Z7102 u44 44) u108 108),Z2002,Z2002⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z519 15),Z4694,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,(R Z5754 u102 102),Z1388,Z1388⟩,⟨Z2230,(R (R (R Z7378 u44 44) u104 104) u108 108),Z2230,Z2230⟩,(R u127 Z3260 127)⟩,⟨⟨Z717,(R (R Z4946 u22 22) u86 86),Z717,Z717⟩,⟨(R u90 Z1539 90),(R (R Z6215 u44 44) u108 108),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2454,Z7644,Z2454,Z2454⟩,Z3521⟩⟩,⟨⟨⟨Z113,Z3823,Z113,Z113⟩,⟨Z971,Z5264,Z971,Z971⟩,⟨Z1834,Z6889,Z1834,Z1834⟩,(R u120 Z2781 120)⟩,⟨⟨Z363,(R (R Z4274 u22 22) u86 86),Z363,Z363⟩,⟨(R Z1256 u26 26),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2041,(R Z7185 u116 116),Z2041,Z2041⟩,(R Z3096 u44 44)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4786 u22 22) u72 72) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1415 u26 26),(R Z5791 u102 102),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2342,(R (R (R Z7469 u44 44) u104 104) u108 108),Z2342,Z2342⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z742 79),(R Z5027 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1627,(R (R Z6431 u44 44) u108 108),Z1627,Z1627⟩,⟨(R u49 Z2515 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R Z5083 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1723,(R (R Z6655 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u113 Z2540 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z999,(R (R Z5317 u22 22) u86 86),Z999,Z999⟩,⟨(R Z1918 u102 102),(R (R Z6966 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u120 (R (R (R Z2911 u88 88) u104 104) u116 116) 120)⟩,⟨⟨(R u65 Z441 65),Z4466,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5484,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2122,(R (R Z7260 u44 44) u108 108),Z2122,Z2122⟩,(R Z3202 u58 58)⟩,⟨⟨Z643,(R (R Z4874 u72 72) u102 102),Z643,Z643⟩,⟨Z1447,Z5839,Z1447,Z1447⟩,⟨Z2364,(R (R Z7524 u88 88) u104 104),Z2364,Z2364⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5166,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,(R Z6757 u104 104),Z1773,Z1773⟩,⟨(R u49 Z2598 49),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R (R Z5350 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1937,(R (R Z7027 u44 44) u108 108),Z1937,Z1937⟩,(R u122 Z3003 122)⟩,⟨⟨(R u90 Z497 90),(R Z4620 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1351,(R Z5721 u102 102),Z1351,Z1351⟩,⟨Z2169,Z7320,Z2169,Z2169⟩,(R u63 Z3242 63)⟩,⟨⟨Z692,Z4924,Z692,Z692⟩,⟨Z1499,Z6063,Z1499,Z1499⟩,⟨(R Z2398 u102 102),(R Z7553 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R Z5200 u22 22) u86 86),Z941,Z941⟩,⟨Z1814,Z6839,Z1814,Z1814⟩,(R u49 Z2719 49)⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4176,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5369 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2022,(R Z7115 u116 116),Z2022,Z2022⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1393,Z5763,Z1393,Z1393⟩,⟨(R Z2238 u108 108),(R Z7399 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨Z721,(R (R Z4951 u22 22) u86 86),Z721,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6247,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,(R Z7660 u104 104),Z2478,Z2478⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z975,(R Z5277 u102 102),Z975,Z975⟩,⟨(R (R Z1867 u104 104) u116 116),Z6907,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u63 Z2823 63)⟩,⟨⟨Z372,(R (R Z4282 u22 22) u86 86),Z372,Z372⟩,⟨(R u90 Z1262 90),(R (R Z5390 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2083,(R (R Z7208 u88 88) u104 104),Z2083,Z2083⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z591 u44 44),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1423 90),(R Z5796 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2347,(R (R Z7494 u88 88) u104 104),Z2347,Z2347⟩,Z3317⟩,⟨⟨(R u79 Z746 79),Z5045,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1631,Z6539,Z1631,Z1631⟩,⟨(R u49 Z2522 49),Z7708,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z5125,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1737,(R (R Z6676 u44 44) u108 108),Z1737,Z1737⟩,⟨(R u49 Z2545 49),(R (R Z7787 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z189 u72 72),(R (R (R Z3988 u22 22) u72 72) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5321 u22 22) u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1923,(R Z6975 u104 104),Z1923,Z1923⟩,(R u122 (R u113 Z2940 113) 122)⟩,⟨⟨Z466,Z4530,Z466,Z466⟩,⟨(R u90 Z1328 90),Z5606,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2134,(R (R Z7275 u104 104) u116 116),Z2134,Z2134⟩,(R u122 Z3214 122)⟩,⟨⟨(R u79 Z648 79),(R Z4883 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1455,Z5856,Z1455,Z1455⟩,⟨Z2375,(R (R Z7532 u88 88) u104 104),Z2375,Z2375⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5178,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1788,(R Z6779 u88 88),Z1788,Z1788⟩,(R u113 Z2634 113)⟩,⟨⟨Z244,Z4078,Z244,Z244⟩,⟨Z1132,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1132,Z1132⟩,⟨Z1941,(R Z7054 u88 88),Z1941,Z1941⟩,(R u122 (R u90 Z3007 90) 122)⟩,⟨⟨(R u90 Z502 90),Z4648,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1364,Z5728,Z1364,Z1364⟩,⟨(R u122 Z2179 122),Z7335,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u127 Z3250 127)⟩,⟨⟨Z696,(R (R Z4937 u22 22) u86 86),Z696,Z696⟩,⟨Z1510,Z6095,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7583 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z951,(R (R Z5206 u22 22) u86 86),Z951,Z951⟩,⟨Z1819,(R Z6849 u104 104),Z1819,Z1819⟩,(R u113 Z2733 113)⟩,⟨⟨(R u15 Z309 15),Z4250,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,(R (R Z5374 u22 22) u86 86),Z1181,Z1181⟩,⟨(R Z2028 u104 104),(R (R Z7132 u44 44) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z551 79),(R Z4747 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,Z5770,Z1401,Z1401⟩,⟨Z2313,Z7426,Z2313,Z2313⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z727 15),Z5006,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6311,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7669 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R Z5283 u102 102),Z979,Z979⟩,⟨Z1871,(R Z6918 u88 88),Z1871,Z1871⟩,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z377,(R (R Z4294 u22 22) u86 86),Z377,Z377⟩,⟨(R u90 Z1268 90),(R (R Z5398 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2089,Z7227,Z2089,Z2089⟩,(R u127 Z3152 127)⟩,⟨⟨Z605,(R (R (R Z4794 u22 22) u72 72) u86 86),Z605,Z605⟩,⟨Z1429,(R Z5802 u102 102),Z1429,Z1429⟩,⟨Z2351,(R Z7504 u88 88),Z2351,Z2351⟩,Z3324⟩,⟨⟨(R u79 Z750 79),Z5068,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R (R Z6551 u44 44) u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2527 113),(R (R Z7723 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z5151,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1760 u102 102),(R (R Z6684 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z7803 u44 44) u108 108),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨Z194,(R (R Z4014 u72 72) u102 102),Z194,Z194⟩,⟨Z1023,(R (R Z5326 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1928,(R Z6985 u104 104),Z1928,Z1928⟩,(R u113 Z2958 113)⟩,⟨⟨(R Z484 u26 26),Z4574,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5643,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2143,(R Z7293 u88 88),Z2143,Z2143⟩,(R u122 Z3221 122)⟩,⟨⟨(R u79 Z659 79),(R Z4899 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1466,Z5864,Z1466,Z1466⟩,⟨Z2381,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2381,Z2381⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5186,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1797,(R Z6795 u88 88),Z1797,Z1797⟩,(R Z2668 u56 56)⟩,⟨⟨(R Z271 u22 22),(R (R Z4126 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1142,(R (R Z5361 u22 22) u86 86),Z1142,Z1142⟩,⟨Z1950,(R Z7084 u88 88),Z1950,Z1950⟩,(R u122 Z3012 122)⟩,⟨⟨Z507,Z4660,Z507,Z507⟩,⟨Z1375,Z5741,Z1375,Z1375⟩,⟨(R Z2184 u108 108),(R (R Z7348 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z706,(R (R Z4942 u22 22) u86 86),Z706,Z706⟩,⟨(R u90 Z1527 90),Z6196,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z966,Z5245,Z966,Z966⟩,⟨Z1825,(R Z6865 u104 104),Z1825,Z1825⟩,Z2753⟩,⟨⟨(R u79 Z343 79),(R (R Z4266 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1199,(R (R Z5381 u22 22) u86 86),Z1199,Z1199⟩,⟨Z2034,(R Z7174 u88 88),Z2034,Z2034⟩,Z3080⟩,⟨⟨Z565,(R Z4776 u72 72),Z565,Z565⟩,⟨Z1411,Z5779,Z1411,Z1411⟩,⟨Z2326,(R (R Z7439 u44 44) u108 108),Z2326,Z2326⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z734 15),Z5015,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,(R Z6363 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2509 49),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3557⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨Z983,Z5296,Z983,Z983⟩,⟨Z1891,(R Z6947 u88 88),Z1891,Z1891⟩,(R u127 Z2849 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z4308 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1315 90),(R (R Z5404 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2107,Z7234,Z2107,Z2107⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z614 u108 108),(R (R Z4850 u72 72) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1433 90),(R Z5812 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2356,(R Z7508 u88 88),Z2356,Z2356⟩,Z3343⟩,⟨⟨(R u79 Z757 79),(R (R Z5075 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6583 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z5080 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6623,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z176,Z3882,Z176,Z176⟩,⟨Z988,(R (R Z5314 u22 22) u86 86),Z988,Z988⟩,⟨Z1911,(R Z6955 u88 88),Z1911,Z1911⟩,(R u120 (R (R (R Z2908 u88 88) u104 104) u116 116) 120)⟩,⟨⟨(R u1 Z426 1),Z4368,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),(R (R Z5417 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2113,Z7249,Z2113,Z2113⟩,(R Z3198 u58 58)⟩,⟨⟨(R u15 Z621 15),(R (R Z4868 u72 72) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1439,Z5828,Z1439,Z1439⟩,⟨Z2361,(R Z7518 u88 88),Z2361,Z2361⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1770,Z6748,Z1770,Z1770⟩,⟨(R u113 Z2577 113),(R (R (R (R Z7824 u44 44) u104 104) u108 108) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4030 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1069,(R (R Z5344 u22 22) u86 86),Z1069,Z1069⟩,⟨Z1934,(R (R (R Z7017 u44 44) u104 104) u108 108),Z1934,Z1934⟩,(R u122 (R u90 Z2998 90) 122)⟩,⟨⟨Z492,(R Z4608 u102 102),Z492,Z492⟩,⟨Z1343,Z5711,Z1343,Z1343⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7313 u88 88) u104 104),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u63 Z3235 63)⟩,⟨⟨Z689,Z4915,Z689,Z689⟩,⟨Z1495,(R (R Z6011 u44 44) u108 108),Z1495,Z1495⟩,⟨(R Z2395 u102 102),(R (R (R Z7549 u88 88) u104 104) u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R (R Z5197 u22 22) u86 86),Z922,Z922⟩,⟨Z1809,(R Z6822 u104 104),Z1809,Z1809⟩,(R u49 Z2706 49)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4158,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1167,(R (R Z5366 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2015,Z7107,Z2015,Z2015⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z525 15),Z4696,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1389,(R Z5756 u102 102),Z1389,Z1389⟩,⟨Z2235,(R (R Z7380 u104 104) u116 116),Z2235,Z2235⟩,(R u127 Z3261 127)⟩,⟨⟨Z718,(R (R Z4947 u22 22) u86 86),Z718,Z718⟩,⟨Z1542,(R (R Z6216 u44 44) u108 108),Z1542,Z1542⟩,⟨(R Z2475 u44 44),(R Z7645 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z972,Z5266,Z972,Z972⟩,⟨Z1837,(R Z6894 u104 104),Z1837,Z1837⟩,(R u120 Z2790 120)⟩,⟨⟨Z365,(R (R Z4276 u22 22) u86 86),Z365,Z365⟩,⟨(R Z1257 u26 26),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2043,(R (R Z7197 u44 44) u108 108),Z2043,Z2043⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4787 u22 22) u72 72) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1418 u26 26),(R Z5792 u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2343,(R (R Z7474 u44 44) u108 108),Z2343,Z2343⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R u79 Z743 79),Z5030,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1628,(R (R Z6432 u44 44) u108 108),Z1628,Z1628⟩,⟨(R u49 Z2516 49),Z7693,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R Z5084 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1733,(R (R Z6656 u44 44) u108 108),Z1733,Z1733⟩,⟨Z2541,(R (R Z7771 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨Z183,(R Z3978 u72 72),Z183,Z183⟩,⟨Z1004,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1004,Z1004⟩,⟨(R Z1919 u102 102),Z6971,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2912⟩,⟨⟨(R u65 Z452 65),Z4470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1325 90),Z5499,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2130,(R Z7265 u104 104),Z2130,Z2130⟩,(R Z3203 u58 58)⟩,⟨⟨(R u79 Z645 79),(R Z4878 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5843,Z1452,Z1452⟩,⟨Z2365,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2365,Z2365⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5167,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1774,(R Z6761 u116 116),Z1774,Z1774⟩,⟨(R u49 Z2610 49),(R (R Z7835 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4058 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R (R Z5351 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1938,(R (R (R Z7028 u44 44) u108 108) u116 116),Z1938,Z1938⟩,(R u122 (R u90 Z3004 90) 122)⟩,⟨⟨(R u90 Z499 90),Z4622,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1355,(R Z5723 u102 102),Z1355,Z1355⟩,⟨(R u122 Z2170 122),Z7321,(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u63 Z3247 63)⟩,⟨⟨Z693,Z4926,Z693,Z693⟩,⟨Z1500,(R Z6075 u104 104),Z1500,Z1500⟩,⟨(R Z2399 u102 102),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z948,(R (R Z5201 u22 22) u86 86),Z948,Z948⟩,⟨Z1815,(R Z6841 u104 104),Z1815,Z1815⟩,(R u113 Z2727 113)⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨(R Z1177 u88 88),(R (R Z5371 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2024 u104 104),(R Z7121 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z544 79),(R Z4740 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1394,Z5767,Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R Z7400 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨Z722,Z4980,Z722,Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6255,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u44 44),(R (R Z7662 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z976,(R Z5279 u102 102),Z976,Z976⟩,⟨(R (R Z1868 u108 108) u116 116),Z6909,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u63 Z2826 63)⟩,⟨⟨Z373,(R (R Z4284 u22 22) u86 86),Z373,Z373⟩,⟨(R u90 Z1264 90),(R (R Z5393 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2084,(R (R (R Z7210 u44 44) u88 88) u108 108),Z2084,Z2084⟩,(R u63 Z3136 63)⟩,⟨⟨Z593,(R (R (R Z4791 u22 22) u72 72) u86 86),Z593,Z593⟩,⟨(R u90 Z1424 90),(R Z5797 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2348,Z2348⟩,Z3318⟩,⟨⟨(R u79 Z747 79),Z5047,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1653 u88 88),Z6540,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2524 49),(R (R (R Z7713 u44 44) u104 104) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z5140,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1753,(R (R (R Z6679 u44 44) u108 108) u116 116),Z1753,Z1753⟩,⟨(R u49 Z2547 49),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4002 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1020 u116 116),(R (R Z5322 u22 22) u86 86),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1925,(R (R Z6977 u44 44) u108 108),Z1925,Z1925⟩,(R u122 (R u113 Z2943 113) 122)⟩,⟨⟨Z472,Z4546,Z472,Z472⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5626,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2135,(R (R Z7278 u44 44) u108 108),Z2135,Z2135⟩,(R u122 Z3215 122)⟩,⟨⟨(R u79 Z656 79),(R Z4884 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1456,Z5858,Z1456,Z1456⟩,⟨Z2377,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2377,Z2377⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z5179,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1789,Z6780,Z1789,Z1789⟩,(R u113 Z2635 113)⟩,⟨⟨Z247,Z4090,Z247,Z247⟩,⟨Z1135,(R (R Z5355 u22 22) u86 86),Z1135,Z1135⟩,⟨Z1942,Z7056,Z1942,Z1942⟩,(R u122 (R u90 Z3009 90) 122)⟩,⟨⟨Z503,Z4650,Z503,Z503⟩,⟨Z1366,Z5736,Z1366,Z1366⟩,⟨Z2180,(R Z7336 u104 104),Z2180,Z2180⟩,(R u127 Z3251 127)⟩,⟨⟨Z697,(R (R Z4939 u22 22) u86 86),Z697,Z697⟩,⟨Z1516,(R (R Z6151 u44 44) u108 108),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7592 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z952,(R (R Z5207 u22 22) u86 86),Z952,Z952⟩,⟨Z1821,(R (R Z6851 u44 44) u108 108),Z1821,Z1821⟩,(R u113 Z2738 113)⟩,⟨⟨(R u15 Z320 15),(R (R Z4254 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1187,(R (R Z5376 u22 22) u86 86),Z1187,Z1187⟩,⟨Z2029,(R (R (R Z7153 u44 44) u104 104) u108 108),Z2029,Z2029⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,Z5773,Z1402,Z1402⟩,⟨Z2315,(R Z7427 u104 104),Z2315,Z2315⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z730 15),Z5008,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6332 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),(R (R Z7670 u104 104) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R Z5284 u102 102),Z980,Z980⟩,⟨Z1873,Z6921,Z1873,Z1873⟩,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z378,(R (R Z4298 u22 22) u86 86),Z378,Z378⟩,⟨Z1274,(R (R Z5399 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2090,Z7230,Z2090,Z2090⟩,(R u127 Z3153 127)⟩,⟨⟨Z608,(R (R (R Z4795 u22 22) u72 72) u86 86),Z608,Z608⟩,⟨Z1430,(R Z5803 u102 102),Z1430,Z1430⟩,⟨Z2352,(R (R Z7505 u88 88) u104 104),Z2352,Z2352⟩,Z3326⟩,⟨⟨(R u79 Z751 79),Z5069,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),(R (R Z6552 u44 44) u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2528 113),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),Z5152,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1761 u102 102),Z6695,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2573 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4018 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u22 22),(R (R Z5340 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1929,(R (R Z6987 u44 44) u108 108),Z1929,Z1929⟩,(R u122 Z2992 122)⟩,⟨⟨Z486,Z4586,Z486,Z486⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5694,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2145,(R (R Z7302 u44 44) u108 108),Z2145,Z2145⟩,(R u122 Z3222 122)⟩,⟨⟨(R u79 Z660 79),(R (R Z4905 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1470,Z5865,Z1470,Z1470⟩,⟨Z2384,(R Z7542 u88 88),Z2384,Z2384⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z904 90),Z5189,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1798,(R (R Z6799 u88 88) u104 104),Z1798,Z1798⟩,(R Z2670 u56 56)⟩,⟨⟨(R Z272 u22 22),(R (R Z4127 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1145,(R (R Z5362 u22 22) u86 86),Z1145,Z1145⟩,⟨Z1978,(R (R Z7088 u88 88) u104 104),Z1978,Z1978⟩,Z3018⟩,⟨⟨Z512,Z4672,Z512,Z512⟩,⟨Z1376,Z5743,Z1376,Z1376⟩,⟨(R Z2212 u44 44),(R Z7355 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3255 127)⟩,⟨⟨Z708,(R (R (R Z4943 u22 22) u86 86) u102 102),Z708,Z708⟩,⟨(R u90 Z1532 90),Z6204,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7634,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z967,(R Z5259 u102 102),Z967,Z967⟩,⟨Z1828,(R (R Z6866 u104 104) u116 116),Z1828,Z1828⟩,(R Z2774 u56 56)⟩,⟨⟨(R u79 Z344 79),(R (R Z4268 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1204 u22 22) u56 56),(R (R (R Z5382 u22 22) u86 86) u102 102),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2035,Z7176,Z2035,Z2035⟩,Z3089⟩,⟨⟨Z567,(R Z4779 u72 72),Z567,Z567⟩,⟨Z1412,Z5782,Z1412,Z1412⟩,⟨Z2329,(R (R Z7448 u44 44) u108 108),Z2329,Z2329⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z735 15),(R Z5021 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1617,(R (R Z6375 u88 88) u104 104),Z1617,Z1617⟩,⟨(R u49 Z2510 49),(R (R Z7680 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3559⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨Z984,Z5297,Z984,Z984⟩,⟨Z1893,(R Z6948 u88 88),Z1893,Z1893⟩,(R u127 Z2850 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4310 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1316 90),(R (R Z5408 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2108,(R Z7235 u116 116),Z2108,Z2108⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z615 u108 108),(R Z4851 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 Z1434 90),(R Z5813 u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2357,(R (R Z7509 u88 88) u116 116),Z2357,Z2357⟩,Z3357⟩,⟨⟨Z758,(R (R Z5076 u22 22) u86 86),Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6584 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R Z7738 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R Z5081 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z177,Z3883,Z177,Z177⟩,⟨Z989,(R (R Z5315 u22 22) u86 86),Z989,Z989⟩,⟨Z1912,(R Z6957 u88 88),Z1912,Z1912⟩,(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5468,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2116,(R Z7250 u104 104),Z2116,Z2116⟩,(R Z3200 u58 58)⟩,⟨⟨(R u15 Z622 15),(R (R Z4869 u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1440,Z5831,Z1440,Z1440⟩,⟨Z2362,(R (R Z7519 u88 88) u116 116),Z2362,Z2362⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1771,(R Z6750 u88 88),Z1771,Z1771⟩,⟨(R u49 Z2595 49),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4034 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R (R Z5345 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,(R Z7018 u104 104),Z1935,Z1935⟩,(R u122 (R u90 Z3001 90) 122)⟩,⟨⟨(R u90 Z495 90),(R Z4616 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1344,Z5712,Z1344,Z1344⟩,⟨Z2167,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2167,Z2167⟩,(R u63 Z3237 63)⟩,⟨⟨Z690,Z4919,Z690,Z690⟩,⟨Z1496,Z6036,Z1496,Z1496⟩,⟨(R Z2396 u102 102),(R (R Z7550 u88 88) u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z939,(R (R Z5198 u22 22) u86 86),Z939,Z939⟩,⟨Z1812,(R (R Z6824 u44 44) u108 108),Z1812,Z1812⟩,(R u49 Z2712 49)⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4164,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1168,(R (R Z5367 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2016,(R (R Z7113 u44 44) u108 108),Z2016,Z2016⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z531 15),Z4706,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R Z5757 u102 102),Z1390,Z1390⟩,⟨(R Z2236 u108 108),(R (R Z7383 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨Z719,(R (R Z4948 u22 22) u86 86),Z719,Z719⟩,⟨(R u90 Z1545 90),Z6220,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2476 u44 44),(R (R Z7647 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z973,Z5267,Z973,Z973⟩,⟨Z1848,(R (R Z6896 u44 44) u108 108),Z1848,Z1848⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨Z366,(R (R (R Z4278 u22 22) u86 86) u102 102),Z366,Z366⟩,⟨(R Z1259 u26 26),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2045,(R Z7203 u88 88),Z2045,Z2045⟩,Z3124⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4788 u22 22) u72 72) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u90 Z1421 90),(R Z5794 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2344,(R Z7489 u88 88),Z2344,Z2344⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R u79 Z744 79),Z5040,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1629,Z6472,Z1629,Z1629⟩,⟨(R u49 Z2518 49),(R (R Z7700 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z5086 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1735,Z6660,Z1735,Z1735⟩,⟨(R u49 Z2542 49),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z187,(R Z3982 u72 72),Z187,Z187⟩,⟨Z1010,(R (R Z5319 u22 22) u86 86),Z1010,Z1010⟩,⟨(R Z1920 u102 102),Z6972,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u49 Z2930 49)⟩,⟨⟨Z459,Z4514,Z459,Z459⟩,⟨(R u90 Z1326 90),Z5598,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2131,(R (R Z7267 u44 44) u108 108),Z2131,Z2131⟩,(R u122 Z3208 122)⟩,⟨⟨(R u79 Z646 79),(R Z4879 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1453,Z5853,Z1453,Z1453⟩,⟨Z2367,(R Z7527 u88 88),Z2367,Z2367⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3706,Z35,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z5170,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1775,(R Z6765 u88 88),Z1775,Z1775⟩,⟨(R u113 Z2632 113),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4060 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5352 u22 22) u86 86),Z1129,Z1129⟩,⟨Z1939,(R (R Z7029 u44 44) u108 108),Z1939,Z1939⟩,(R u122 Z3005 122)⟩,⟨⟨Z500,Z4626,Z500,Z500⟩,⟨Z1356,Z5726,Z1356,Z1356⟩,⟨Z2171,(R (R Z7327 u44 44) u108 108),Z2171,Z2171⟩,(R u127 Z3248 127)⟩,⟨⟨Z694,(R Z4928 u102 102),Z694,Z694⟩,⟨Z1503,(R (R Z6083 u44 44) u108 108),Z1503,Z1503⟩,⟨(R Z2400 u102 102),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z949,(R (R Z5203 u22 22) u86 86),Z949,Z949⟩,⟨Z1817,(R (R Z6843 u44 44) u108 108),Z1817,Z1817⟩,(R u113 Z2731 113)⟩,⟨⟨(R u15 Z305 15),(R (R Z4190 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R (R Z5372 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2025 u104 104),(R (R Z7123 u44 44) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z4742 u72 72) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1399,Z5768,Z1399,Z1399⟩,⟨Z2241,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2241,Z2241⟩,(R u63 Z3268 63)⟩,⟨⟨Z723,Z4989,Z723,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6275 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2496,(R Z7664 u116 116),Z2496,Z2496⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z977,(R Z5280 u102 102),Z977,Z977⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6910 u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u127 (R u120 Z2834 120) 127)⟩,⟨⟨Z374,(R (R Z4286 u22 22) u86 86),Z374,Z374⟩,⟨(R u90 Z1265 90),(R (R Z5395 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2086,(R (R Z7212 u88 88) u116 116),Z2086,Z2086⟩,(R u63 Z3140 63)⟩,⟨⟨Z599,(R (R (R Z4792 u22 22) u72 72) u86 86),Z599,Z599⟩,⟨Z1425,(R Z5798 u102 102),Z1425,Z1425⟩,⟨Z2349,(R Z7501 u88 88),Z2349,Z2349⟩,Z3320⟩,⟨⟨(R u79 Z748 79),Z5052,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1654 u88 88),Z6548,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2525 113),(R Z7714 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z5149,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1758,(R (R (R Z6680 u44 44) u108 108) u116 116),Z1758,Z1758⟩,⟨(R u49 Z2548 49),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4006 u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5323 u22 22) u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1926,Z6978,Z1926,Z1926⟩,(R u122 (R u113 Z2946 113) 122)⟩,⟨⟨(R Z480 u26 26),Z4550,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5636,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2136,(R (R (R Z7284 u44 44) u108 108) u116 116),Z2136,Z2136⟩,Z3218⟩,⟨⟨(R u79 Z657 79),(R Z4889 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,Z5859,Z1464,Z1464⟩,⟨Z2378,(R (R Z7536 u88 88) u116 116),Z2378,Z2378⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u22 22),Z5181,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1791,(R Z6793 u88 88),Z1791,Z1791⟩,(R u113 Z2636 113)⟩,⟨⟨Z262,Z4114,Z262,Z262⟩,⟨Z1136,(R (R Z5356 u22 22) u86 86),Z1136,Z1136⟩,⟨Z1943,(R (R Z7063 u44 44) u108 108),Z1943,Z1943⟩,(R u122 (R u90 Z3010 90) 122)⟩,⟨⟨(R u90 Z504 90),Z4656,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1367,Z5738,Z1367,Z1367⟩,⟨(R u122 Z2181 122),(R (R Z7338 u44 44) u108 108),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u127 Z3252 127)⟩,⟨⟨Z702,(R (R Z4940 u22 22) u86 86),Z702,Z702⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z6152 u44 44) u108 108),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3493⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨Z962,Z5236,Z962,Z962⟩,⟨Z1822,(R Z6853 u116 116),Z1822,Z1822⟩,(R u113 Z2739 113)⟩,⟨⟨(R u79 Z340 79),(R (R Z4256 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1188,(R (R Z5378 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2031,(R Z7154 u104 104),Z2031,Z2031⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4768 u22 22) u72 72) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,Z5774,Z1403,Z1403⟩,⟨Z2318,(R (R Z7429 u44 44) u108 108),Z2318,Z2318⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z731 15),Z5010,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6356 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z7673 u44 44) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3551⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z981,Z5288,Z981,Z981⟩,⟨Z1874,(R (R Z6927 u44 44) u108 108),Z1874,Z1874⟩,(R u127 Z2846 127)⟩,⟨⟨Z406,(R (R Z4300 u22 22) u86 86),Z406,Z406⟩,⟨Z1280,(R (R Z5401 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2096,(R Z7231 u104 104),Z2096,Z2096⟩,(R u127 Z3154 127)⟩,⟨⟨Z612,(R (R (R Z4797 u22 22) u72 72) u86 86),Z612,Z612⟩,⟨(R u90 Z1431 90),(R Z5807 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2354,(R Z7506 u88 88),Z2354,Z2354⟩,Z3327⟩,⟨⟨(R u79 Z752 79),Z5071,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,Z6555,Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R (R Z7725 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z810 u72 72),(R Z5157 u102 102),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1762,Z6719,Z1762,Z1762⟩,⟨(R u113 Z2574 113),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4022 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1048 u22 22),(R (R Z5341 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1930,(R (R Z6996 u44 44) u108 108),Z1930,Z1930⟩,(R u122 Z2994 122)⟩,⟨⟨(R u90 Z488 90),(R Z4600 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5698,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2154,(R Z7307 u88 88),Z2154,Z2154⟩,Z3223⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨Z1481,Z5868,Z1481,Z1481⟩,⟨Z2386,(R Z7544 u88 88),Z2386,Z2386⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z905 90),(R (R Z5193 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1799,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1799,Z1799⟩,(R Z2672 u56 56)⟩,⟨⟨(R Z273 u22 22),(R (R Z4128 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1150,(R (R Z5363 u22 22) u86 86),Z1150,Z1150⟩,⟨Z1981,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1981,Z1981⟩,(R u63 Z3023 63)⟩,⟨⟨(R u15 Z513 15),Z4690,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1381,Z5746,Z1381,Z1381⟩,⟨(R Z2214 u44 44),(R (R Z7357 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨Z712,(R (R Z4944 u22 22) u86 86),Z712,Z712⟩,⟨(R u90 Z1533 90),Z6212,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7639,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z969,Z5260,Z969,Z969⟩,⟨Z1830,(R (R (R Z6875 u44 44) u108 108) u116 116),Z1830,Z1830⟩,(R (R Z2775 u22 22) u56 56)⟩,⟨⟨(R u79 Z346 79),(R (R Z4270 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R (R Z5383 u22 22) u86 86) u102 102),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2037,(R Z7181 u104 104),Z2037,Z2037⟩,(R (R Z3092 u44 44) u58 58)⟩,⟨⟨Z568,(R Z4780 u72 72),Z568,Z568⟩,⟨Z1413,(R Z5789 u102 102),Z1413,Z1413⟩,⟨Z2338,(R (R Z7463 u44 44) u108 108),Z2338,Z2338⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨(R u15 Z737 15),(R Z5023 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1623,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1623,Z1623⟩,⟨(R u49 Z2511 49),Z7689,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z985,Z5303,Z985,Z985⟩,⟨Z1894,(R Z6951 u88 88),Z1894,Z1894⟩,(R u127 Z2852 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4312 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1317 90),(R (R Z5411 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2109,Z7236,Z2109,Z2109⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z616 u108 108),(R Z4855 u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1435 90),Z5817,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2358,(R Z7510 u88 88),Z2358,Z2358⟩,Z3372⟩,⟨⟨(R u15 Z759 15),(R (R Z5077 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R (R Z5082 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R (R (R Z6636 u44 44) u104 104) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨Z990,(R (R Z5316 u22 22) u86 86),Z990,Z990⟩,⟨Z1913,Z6960,Z1913,Z1913⟩,(R u120 (R (R (R Z2910 u88 88) u104 104) u116 116) 120)⟩,⟨⟨(R u65 Z437 65),Z4454,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R Z5477 u102 102),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2121,(R (R Z7252 u44 44) u108 108),Z2121,Z2121⟩,Z3201⟩,⟨⟨(R u15 Z634 15),(R (R Z4872 u72 72) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1445,Z5833,Z1445,Z1445⟩,⟨Z2363,(R Z7522 u88 88),Z2363,Z2363⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1772,Z6752,Z1772,Z1772⟩,⟨(R u49 Z2597 49),(R (R Z7827 u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R (R Z5348 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1936,(R (R Z7022 u44 44) u108 108),Z1936,Z1936⟩,(R u122 Z3002 122)⟩,⟨⟨Z496,(R Z4618 u102 102),Z496,Z496⟩,⟨Z1349,(R Z5717 u102 102),Z1349,Z1349⟩,⟨(R u122 Z2168 122),(R (R Z7317 u88 88) u116 116),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u63 Z3239 63)⟩,⟨⟨Z691,(R (R Z4921 u22 22) u86 86),Z691,Z691⟩,⟨Z1497,Z6059,Z1497,Z1497⟩,⟨Z2397,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2397,Z2397⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R (R (R Z5199 u22 22) u86 86) u102 102),Z940,Z940⟩,⟨Z1813,(R Z6826 u116 116),Z1813,Z1813⟩,(R u49 Z2717 49)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4166,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,(R (R Z5368 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2019,Z7114,Z2019,Z2019⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z539 79),Z4718,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1392,Z5761,Z1392,Z1392⟩,⟨(R Z2237 u108 108),(R (R (R Z7389 u44 44) u108 108) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3264⟩,⟨⟨Z720,(R (R Z4950 u22 22) u86 86),Z720,Z720⟩,⟨(R Z1550 u86 86),Z6245,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2477 u44 44),(R (R Z7655 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z974,(R Z5268 u102 102),Z974,Z974⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6903 u88 88),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,Z2806⟩,⟨⟨Z369,(R (R (R Z4280 u22 22) u86 86) u102 102),Z369,Z369⟩,⟨(R Z1260 u26 26),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2048,(R Z7204 u88 88),Z2048,Z2048⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4789 u22 22) u72 72) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1422 90),(R Z5795 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2345,(R Z7490 u88 88),Z2345,Z2345⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z745 79),Z5043,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1630,(R (R Z6476 u44 44) u108 108),Z1630,Z1630⟩,⟨(R u49 Z2520 49),(R (R Z7707 u44 44) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R Z5087 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1736,(R (R Z6675 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u49 Z2544 49),(R (R Z7782 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z3986 u22 22) u72 72) u86 86),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5320 u22 22) u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z1922 u102 102),Z6974,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u49 Z2932 49)⟩,⟨⟨Z463,Z4522,Z463,Z463⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5601,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2133,(R (R (R Z7273 u44 44) u104 104) u108 108),Z2133,Z2133⟩,Z3212⟩,⟨⟨(R u79 Z647 79),(R Z4881 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1454,Z5855,Z1454,Z1454⟩,⟨Z2368,(R (R Z7528 u88 88) u116 116),Z2368,Z2368⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5177,Z864,Z864⟩,⟨Z1783,(R Z6776 u116 116),Z1783,Z1783⟩,(R u113 Z2633 113)⟩,⟨⟨(R u65 Z239 65),Z4070,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1130,(R (R Z5353 u22 22) u86 86),Z1130,Z1130⟩,⟨Z1940,(R (R Z7048 u44 44) u108 108),Z1940,Z1940⟩,(R u122 (R u90 Z3006 90) 122)⟩,⟨⟨(R u90 Z501 90),Z4646,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1362,Z5727,Z1362,Z1362⟩,⟨(R u122 Z2172 122),Z7332,(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u127 Z3249 127)⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨Z1504,(R (R Z6084 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2401,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2401,Z2401⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z950,(R (R Z5204 u22 22) u86 86),Z950,Z950⟩,⟨Z1818,(R Z6845 u116 116),Z1818,Z1818⟩,(R u113 Z2732 113)⟩,⟨⟨(R u15 Z308 15),(R (R Z4192 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2027 u104 104),(R Z7130 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z550 79),(R Z4745 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1400,Z5769,Z1400,Z1400⟩,⟨Z2300,Z7412,Z2300,Z2300⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z726 15),(R Z5003 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6276 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z7668 u44 44) u104 104) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z978,(R Z5281 u102 102),Z978,Z978⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z6912 u44 44) u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z375,(R (R Z4290 u22 22) u86 86),Z375,Z375⟩,⟨(R u90 Z1267 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2087,(R (R Z7222 u44 44) u108 108),Z2087,Z2087⟩,(R u127 Z3151 127)⟩,⟨⟨Z602,(R (R (R Z4793 u22 22) u72 72) u86 86),Z602,Z602⟩,⟨Z1428,(R Z5801 u102 102),Z1428,Z1428⟩,⟨Z2350,(R Z7502 u88 88),Z2350,Z2350⟩,Z3322⟩,⟨⟨(R u79 Z749 79),(R (R Z5057 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R (R Z6549 u44 44) u108 108),Z1655,Z1655⟩,⟨(R u113 Z2526 113),(R (R Z7718 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),Z5150,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1759 u102 102),(R (R Z6683 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2551 49),(R Z7799 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4010 u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5325 u22 22) u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1927,(R Z6979 u116 116),Z1927,Z1927⟩,(R u122 (R u113 Z2947 113) 122)⟩,⟨⟨(R Z483 u26 26),(R Z4554 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1331 90),Z5639,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2141,(R (R Z7285 u44 44) u108 108),Z2141,Z2141⟩,(R u122 Z3220 122)⟩,⟨⟨(R u79 Z658 79),(R Z4894 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1465,Z5862,Z1465,Z1465⟩,⟨Z2380,(R (R Z7539 u88 88) u104 104),Z2380,Z2380⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z888 u26 26),Z5183,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1796,(R Z6794 u88 88),Z1796,Z1796⟩,(R Z2645 u116 116)⟩,⟨⟨(R Z270 u22 22),(R (R Z4125 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1141,(R (R Z5359 u22 22) u86 86),Z1141,Z1141⟩,⟨Z1944,(R Z7083 u88 88),Z1944,Z1944⟩,(R u122 (R u90 Z3011 90) 122)⟩,⟨⟨(R u90 Z505 90),Z4658,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1369,Z5739,Z1369,Z1369⟩,⟨(R u122 Z2182 122),(R Z7340 u116 116),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u127 Z3253 127)⟩,⟨⟨Z705,(R (R Z4941 u22 22) u86 86),Z705,Z705⟩,⟨(R (R Z1526 u22 22) u26 26),Z6184,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z964,(R Z5238 u102 102),Z964,Z964⟩,⟨Z1824,(R (R (R Z6864 u44 44) u104 104) u108 108),Z1824,Z1824⟩,(R u113 Z2745 113)⟩,⟨⟨(R u79 Z341 79),(R (R Z4262 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1190,(R (R Z5380 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2032,(R (R Z7163 u44 44) u108 108),Z2032,Z2032⟩,Z3071⟩,⟨⟨(R u79 Z557 79),(R (R Z4775 u72 72) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,Z5778,Z1404,Z1404⟩,⟨Z2319,(R Z7431 u116 116),Z2319,Z2319⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u15 Z732 15),Z5013,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6359 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7678 u44 44) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3553⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨Z982,Z5293,Z982,Z982⟩,⟨Z1879,(R Z6932 u88 88),Z1879,Z1879⟩,(R u127 Z2847 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z4306 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,(R (R Z5402 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2104,(R (R Z7233 u44 44) u108 108),Z2104,Z2104⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4798 u22 22) u72 72) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1432 90),(R Z5810 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2355,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2355,Z2355⟩,Z3328⟩,⟨⟨(R u79 Z754 79),(R (R Z5073 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6563,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z7734 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u102 102),(R (R Z6726 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z7810 u44 44) u108 108),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4024 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R (R Z5342 u22 22) u86 86),Z1063,Z1063⟩,⟨Z1931,(R (R Z7004 u44 44) u108 108),Z1931,Z1931⟩,(R u122 (R u90 Z2995 90) 122)⟩,⟨⟨Z489,(R Z4604 u102 102),Z489,Z489⟩,⟨(R u90 Z1335 90),Z5709,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z7308 u88 88),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,(R u63 Z3232 63)⟩,⟨⟨Z677,Z4910,Z677,Z677⟩,⟨Z1490,Z5915,Z1490,Z1490⟩,⟨Z2387,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z2387,Z2387⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u86 86),(R (R Z5195 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1800,(R Z6802 u88 88),Z1800,Z1800⟩,(R Z2673 u56 56)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4146,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1154,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1154,Z1154⟩,⟨Z2001,(R Z7091 u88 88),Z2001,Z2001⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z518 15),Z4692,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,(R Z5753 u102 102),Z1382,Z1382⟩,⟨Z2229,(R (R Z7372 u44 44) u108 108),Z2229,Z2229⟩,(R u127 Z3259 127)⟩,⟨⟨Z715,(R (R Z4945 u22 22) u86 86),Z715,Z715⟩,⟨(R u90 Z1538 90),(R (R Z6213 u44 44) u108 108),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7640 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,Z5263,Z970,Z970⟩,⟨Z1831,(R Z6887 u88 88),Z1831,Z1831⟩,(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z356,(R (R Z4272 u22 22) u86 86),Z356,Z356⟩,⟨Z1235,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1235,Z1235⟩,⟨Z2039,(R (R Z7183 u44 44) u108 108),Z2039,Z2039⟩,(R (R Z3094 u44 44) u58 58)⟩,⟨⟨Z579,(R (R (R Z4784 u22 22) u72 72) u86 86),Z579,Z579⟩,⟨Z1414,(R Z5790 u102 102),Z1414,Z1414⟩,⟨Z2339,Z7464,Z2339,Z2339⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z741 15),(R Z5025 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1624,Z6428,Z1624,Z1624⟩,⟨(R u49 Z2514 49),(R Z7690 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3561⟩⟩,⟨⟨⟨Z165,Z3880,Z165,Z165⟩,⟨Z986,Z5306,Z986,Z986⟩,⟨Z1896,(R (R Z6952 u88 88) u104 104),Z1896,Z1896⟩,(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩,⟨⟨(R u1 Z421 1),Z4330,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z5413 u22 22) u86 86),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2110,(R Z7241 u104 104),Z2110,Z2110⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z617 u108 108),(R Z4861 u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1437,Z5826,Z1437,Z1437⟩,⟨Z2359,(R Z7512 u88 88),Z2359,Z2359⟩,Z3378⟩,⟨⟨(R u15 Z760 15),(R (R Z5078 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6612 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22632 ok22632)
