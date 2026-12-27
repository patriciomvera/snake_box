import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 127550597431344) (lf 57349)) (node (lf 103914386137229) (lf 1425454) (lf 103914386137229) (lf 103914386137229)) (node (lf 1486246157188947978) (lf 90166329212964) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1126030764498567338) (lf 7305757404690416893960) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 684626317392527492) (lf 3408215) (lf 1098993765584830546) (lf 684626317392527492)) (node (lf 56628003266567) (lf 6863008546213539004462) (lf 56628003266567) (lf 56628003266567)) (node (lf 63228026216531) (lf 1044940128319766570) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 738671708655091732) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 8043744299713359953998) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 105015977639996) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 801730896981262372) (lf 16980599027) (lf 16980599027))) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115557187741) (lf 747674510333100044) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 127550328922200) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 1098969576328855590) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 990889781804892210) (lf 1409359877)) (node (lf 1319067) (lf 1966192) (lf 1319067) (lf 1319067)) (node (lf 14765654218) (lf 945860936114782244) (lf 14765654218) (lf 14765654218)) (node (lf 16175194347) (lf 6789068428839538032652) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 3440993) (lf 13624369291) (lf 13624369291)) (node (lf 1342130966965346314) (lf 9150666020136072118318) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1089990970954113170) (lf 122609505796144) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121147479) (lf 81369766428692) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 123154966773776) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9298167937122211463254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067548) (lf 108864469663814) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366077) (lf 6936804524210208047140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715094462601) (lf 7896071238244798824472) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564855) (lf 76972190007308) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 1099005867393450088) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 7674692304856976687146) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3506497) (lf 101162318233656) (lf 1105927)) (node (lf 2214830105) (lf 117660629778496) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 1098968476817285156) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084186161) (lf 828739301008605196) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1155211) (lf 3244397) (lf 1155211) (lf 1155211)) (node (lf 103365502861452) (lf 117661569302606) (lf 103365502861452) (lf 103365502861452)) (node (lf 103367511432038939215151174) (lf 134148203995184) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440295481) (lf 828743702544842772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161436819) (lf 123154966773776) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780440) (lf 738665112055087112) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980353181) (lf 1004423676739420234) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606779068) (lf 909817290588504100) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389979) (lf 105563585773596) (lf 6107389979) (lf 6107389979)) (node (lf 2654308) (lf 1004393986301149204) (lf 2654308) (lf 2654308)) (node (lf 16040911015) (lf 6936714436824497684488) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 909828284765110320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 1044938474623008828) (lf 11208417415)) (node (lf 15100813465) (lf 131956025983066) (lf 15100813465) (lf 15100813465)) (node (lf 15101206735) (lf 1044940128051331110) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 8560136003903971360780) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 3408249) (lf 5301723143) (lf 5301723143)) (node (lf 62125695688721) (lf 9150566947541339553850) (lf 62125695688721) (lf 62125695688721)) (node (lf 1549304248956297240) (lf 122607492759602) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141303956283577) (lf 81371108933652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 702645114753925252) (lf 9150666003643397701648) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916399583387) (lf 1004418174752014344) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471083827036192) (lf 114356457824336) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056415) (lf 801731996492890150) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 131951865233436) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430036103) (lf 1004418175557320724) (lf 14430036103) (lf 14430036103)) (node (lf 16712016103) (lf 74774038839304) (lf 16712016103) (lf 16712016103)) (node (lf 3473693) (lf 1044943972181000240) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 9002839868166017318962) (lf 155655)) (node (lf 6936696433977169445004) (lf 117659421818926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893197963) (lf 1004400584444756004) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 846751502642413576) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3211609) (lf 1099005860212736104) (lf 2885787659)) (node (lf 1324114369164140550) (lf 9297996778346138517550) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1522279351986053138) (lf 1099000916034355242) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 1675405039932162148) (lf 9002758786880050085908) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 82209907429036952849072136) (lf 83572547584016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424767508503) (lf 9298122896727891165262) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 1044938474622804028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 909817289648767012) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 8264925054926368129048) (lf 31337759301641) (lf 31337759301641)) (node (lf 139100906021021) (lf 122604942131212) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 7248535640) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 846770192460939306) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483134469) (lf 3211577) (lf 846777890921480248) (lf 2483134469)) (node (lf 1826977) (lf 105565330604086) (lf 1826977) (lf 1826977)) (node (lf 14765654156) (lf 90166329540644) (lf 14765654156) (lf 14765654156)) (node (lf 16040943823) (lf 666609717912698892) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 3539297) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550758539) (lf 117659958689846) (lf 12550758539) (lf 12550758539)) (node (lf 16443482261) (lf 6376063024) (lf 16443482261) (lf 16443482261)) (node (lf 16712130803) (lf 1098959680723877908) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570224147) (lf 95667175669776) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023607) (lf 9150666047623862812768) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 1004423676470984774) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 828752497295687716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715631349897) (lf 8043708241229526974488) (lf 101715631349897) (lf 101715631349897)) (node (lf 96716463925156082222497824) (lf 1044940126306500620) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449944167) (lf 6051162634893771505672) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 9002947950159027896362) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 7453376421863937851452) (lf 4764803079)) (node (lf 2214797329) (lf 138551351017536) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125265038) (lf 122606686961702) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225344864161882050265136) (lf 76971719917580) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1187981) (lf 3285391) (lf 1187981) (lf 1187981)) (node (lf 61026049777679) (lf 138552290541646) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951430) (lf 860290894866645042) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 8560136008302017871892) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 7600923328666862616592) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 105012487651336) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 111057922941002) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 8117504231320823922724) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 123155772080156) (lf 14698127515) (lf 14698127515)) (node (lf 21744091140) (lf 801722103908155412) (lf 21744091140) (lf 21744091140)) (node (lf 9076870068535266164902) (lf 6936723444023752441864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 990893079265738800) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3408207) (lf 990895279363031100) (lf 1122313)) (node (lf 8265006124671490523280) (lf 138553498501216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16174948559) (lf 1099000915765919782) (lf 16174948559) (lf 16174948559)) (node (lf 8255332403) (lf 936825695555420172) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745239183) (lf 3539321) (lf 11745239183) (lf 11745239183)) (node (lf 63225878437907) (lf 8043708263219759530048) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033349713947) (lf 1004406083345154104) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 9003056024455457079316) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691192343) (lf 7084252369413516525592) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 1004423672310235144) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005126304) (lf 115461539430482) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2023615) (lf 990883183661023270) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 8265006121918684200988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15637995657) (lf 990873288258060308) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 801715507710803976) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 1098989367538040880) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 891810590002561074) (lf 1138821)) (node (lf 8117414155484147122316) (lf 138550143057966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314800843) (lf 891802892548751396) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868452) (lf 9002857859474782650376) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033517067) (lf 3440987) (lf 5033517067) (lf 5033517067)) (node (lf 127005875298439) (lf 9298023799943902789678) (lf 127005875298439) (lf 127005875298439)) (node (lf 16309215443) (lf 105015708942384) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 7674611227969055965204) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 7084252365015470014480) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 9298140911126400680014) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 122608163848252) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 990882084149395492) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898730652) (lf 891789698409218060) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 1044957723861254236) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 990885382684278826) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 303109) (lf 3440955) (lf 891813887195267128) (lf 303109)) (node (lf 1826971) (lf 131953610063926) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 1004423674189283364) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 7674584201973245181964) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206973497100812292) (lf 3309923) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1053944579064422538) (lf 105565599039546) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134155184259220) (lf 122610311200816) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880279) (lf 6936804515414115024916) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 9150368766067990708240) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242404376) (lf 122608834625599) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14832853149) (lf 122608834936902) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 7453331372673524531236) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 828746454143238280) (lf 9298122867041077215256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96718788228421268019740704) (lf 122604942622732) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449927719) (lf 630578721870413832) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 846774590507466800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 8560199080687033729084) (lf 4764917767)) (node (lf 6509830161) (lf 131955220676686) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412305) (lf 1004403883113906214) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 1098955282677366796) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286285) (lf 3482023) (lf 1286285) (lf 1286285)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 1004418177570586674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 9002902902068126203924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243008891927830532) (lf 9150449830861283524624) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 67624059232299) (lf 828737102455177224) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 1004418179583852624) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1044925280483475492) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 95667980976156) (lf 14698111115) (lf 14698111115)) (node (lf 1468220762757849094) (lf 1004403881905946644) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13282196226605860044900) (lf 6936741458422261956616) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277077) (lf 891816085010481200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188963496369373188) (lf 3211601) (lf 1098987168514900038) (lf 1188963496369373188)) (node (lf 160535408844804) (lf 100067235512366) (lf 160535408844804) (lf 160535408844804)) (node (lf 1843409) (lf 860288695306485802) (lf 1843409) (lf 1843409)) (node (lf 16443662547) (lf 8560280119092047478796) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 9150548936441364922432) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 1004418177973239864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968632) (lf 747687704002871332) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10268893319) (lf 95667712540696) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 74774039224328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 1044950569250971730) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 9002812839971183280166) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 7896134290838605381660) (lf 103914386186389) (lf 103914386186389)) (node (lf 15570878600) (lf 105013293449236) (lf 15570878600) (lf 15570878600)) (node (lf 7315742795) (lf 7453313342881852227592) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 114356457701424) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 945853785531105330) (lf 1204363)) (node (lf 516129) (lf 1687630) (lf 516129) (lf 516129)) (node (lf 14832771275) (lf 1004413778584485924) (lf 14832771275) (lf 14832771275)) (node (lf 7584210991) (lf 990866692060708872) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 3277149) (lf 13624254603) (lf 13624254603)) (node (lf 126456052375686) (lf 9150548926545760272430) (lf 126456052375686) (lf 126456052375686)) (node (lf 16309182611) (lf 122608163455024) (lf 16309182611) (lf 16309182611)) (node (lf 16712114405) (lf 828743699055116308) (lf 16712114405) (lf 16712114405))) (node (node (lf 720655664502898824) (lf 100065222246416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968320663) (lf 8855419057754612645974) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567320846489067610) (lf 936857580520210502) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732019293) (lf 6789203550022498926628) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054252200188107210772) (lf 123155503644696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516151) (lf 936825694683004940) (lf 516151) (lf 516151)) (node (lf 958565) (lf 127556167499880) (lf 958565) (lf 958565)) (node (lf 17248952513) (lf 7674647268860702900266) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 936849884811231288) (lf 10000375941)) (node (lf 1564815) (lf 123157785346106) (lf 1564815) (lf 1564815)) (node (lf 114912858300615) (lf 105014367191076) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946257) (lf 747674507178983436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86321394720907) (lf 3228009) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684927117) (lf 113262583201856) (lf 12684927117) (lf 12684927117)) (node (lf 48934106587159) (lf 12818677808) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 7748461254658811691028) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 105562780467216) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 630578720997998600) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980386013) (lf 111063492919370) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 7674737337554715590692) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 9150666008041444212760) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151800) (lf 738671709124853780) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 666607518889443336) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 97863783039024) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 9002947960054632546364) (lf 11208302727)) (node (lf 12953329821) (lf 131955757547606) (lf 12953329821) (lf 12953329821)) (node (lf 1513262256791076880) (lf 1004418176765280294) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507124957392) (lf 7674674273965792755724) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5301739535) (lf 3277173) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260750) (lf 131956428636256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769369) (lf 1004423675128807474) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554793) (lf 945837292856688660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657349) (lf 9150512881256066826256) (lf 86321931657349) (lf 86321931657349)) (node (lf 94905178124558541550600218) (lf 1004411577682149384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800657) (lf 990906273606893648) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105567) (lf 1098968476817391652) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430101703) (lf 1004413777510744084) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098150) (lf 828737101985349640) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3424537) (lf 1044938474622779440) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10268778631) (lf 3227987) (lf 990906274479308880) (lf 10268778631)) (node (lf 15302172804) (lf 119858445107246) (lf 15302172804) (lf 15302172804)) (node (lf 16174948497) (lf 105014769680426) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 738671705970737172) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 133053390700723) (lf 9150593972437638709312) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733373595) (lf 1044957721445335096) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 7674611236765148987428) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 117657945423896) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 1004384090159480844) (lf 68723839311931) (lf 68723839311931)) (node (lf 1594336947366314084) (lf 120959097602136) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8658067553) (lf 846767996659007526) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 8855401011470265925660) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081278475) (lf 1004393987374891044) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 8117396129536604045320) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 7248478256) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 1099005860212703280) (lf 90117)) (node (lf 121506572181645) (lf 100067235512366) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694858) (lf 122606552743972) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 68727060930667) (lf 7453331357280361742344) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3424599) (lf 120953527566424) (lf 1138699)) (node (lf 56628540137479) (lf 7084369475098456277038) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033618214931) (lf 1044957720505810986) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 9002749779680795328532) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44533509398541) (lf 3539327) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772796967) (lf 8265105228598277226574) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 122608163684412) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 828752495148138532) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 1004393985764278284) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 127558314950744) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 1044926380263669798) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 9003056040948131495986) (lf 2483101701)) (node (lf 1319063) (lf 2031736) (lf 1319063) (lf 1319063)) (node (lf 13960298636) (lf 945846088077295652) (lf 13960298636) (lf 13960298636)) (node (lf 16175194343) (lf 6936642381429482881036) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 12550791339) (lf 9298239972726016966702) (lf 12550791339) (lf 12550791339)) (node (lf 16443482323) (lf 115461539381296) (lf 16443482323) (lf 16443482323)) (node (lf 8121147447) (lf 990873288056373268) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 131951059927056) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9150666042126304673878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 108858027212870) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 7305739405685070168100) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88520954912905) (lf 8265006119719660945432) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564847) (lf 122604942458892) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 134153237332076) (lf 16443547813) (lf 16443547813)) (node (lf 3252619) (lf 8560136020396645777450) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1098979471933505592) (lf 1006706695)) (node (lf 2214830097) (lf 123158187999296) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297862) (lf 1099000915631702052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722499121) (lf 846753699786522636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731940485) (lf 3309933) (lf 9731940485) (lf 9731940485)) (node (lf 12617810060) (lf 119860592590926) (lf 12617810060) (lf 12617810060)) (node (lf 103367511432038939215151126) (lf 134155384815664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122649) (lf 7305757411287486660628) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 1004392885984198664) (lf 136351858475160) (lf 136351858475160)) (node (lf 16980353181) (lf 1044946177043005514) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 8560199067492894195748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537361555) (lf 113260167282716) (lf 10537361555) (lf 10537361555)) (node (lf 2654212) (lf 1004396185324437524) (lf 2654212) (lf 2654212)) (node (lf 16577781959) (lf 7674584199774221926408) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 936849882931986480) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 103361341489212) (lf 13355901063)) (node (lf 12953329809) (lf 138553095848026) (lf 12953329809) (lf 12953329809)) (node (lf 16174948559) (lf 1044957720237375526) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 846753703007846412) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3424633) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446929) (lf 9298167921729048674362) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 1098983324385181746) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 1098959680724205588) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237015) (lf 9298239956233342550032) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 105012487979016) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942032) (lf 122609506025552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056383) (lf 828753594659766310) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 138548935098396) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442438) (lf 105013293285396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175145189) (lf 1098953083654111240) (lf 16175145189) (lf 16175145189)) (node (lf 3490077) (lf 108858899480624) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 8560136024794692288562) (lf 155659)) (node (lf 8117288054694580748428) (lf 123156980039726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772377291) (lf 860288694903832612) (lf 15772377291) (lf 15772377291)) (node (lf 1639371844329750628) (lf 8117414143935113560072) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033271307) (lf 3277145) (lf 5033271307) (lf 5033271307)) (node (lf 10847144912193109417990) (lf 7896071250339426730030) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1522279352254488594) (lf 105015306240048) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 1675407238955417700) (lf 765693303735009300) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 79724190736521) (lf 85771570872336) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 8265123242996786741326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1044940129527726140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 936838887815643172) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143619751945) (lf 9150368770466037219352) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 801717705861644300) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 14966161496) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 909820588183650346) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 106501) (lf 3326265) (lf 8560136028093227171896) (lf 106501)) (node (lf 1269911) (lf 113261912113206) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 122606553071652) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559941) (lf 3162467) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772115115) (lf 131953610063926) (lf 15772115115) (lf 15772115115)) (node (lf 16376365266) (lf 14965997616) (lf 16376365266) (lf 16376365266)) (node (lf 16712130791) (lf 6789203541226405904404) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 7084333429808762830864) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 9298240000213807661152) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810651) (lf 1044943972181205062) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672121417788) (lf 8560118002699601379364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6789122479188201341064) (lf 8043744270026546003992) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788228421268288241712) (lf 1044912086343999500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986815079) (lf 6789032397843495747592) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 1044928579286925354) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8560181066288524214332) (lf 2617368583)) (node (lf 4362346521) (lf 117661569302606) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 860285396503117862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991998988336) (lf 990868890009862156) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537246853) (lf 3375473) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169894) (lf 119861129461846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999917328870719638) (lf 1004411580500721714) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024345) (lf 846758101054357524) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1243008891927830546) (lf 7896071233846752313360) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 33539064487979) (lf 122604673695752) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 122609103372362) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 8560226089090658467876) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 131951865233436) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1004400583371014164) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 747672312182259720) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 1044936275599491120) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 1044938474891575356) (lf 13745036271621)) (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (node (lf 14027448465) (lf 105014769352746) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 9002947933666353479692) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 3187075) (lf 13892722831) (lf 13892722831)) (node (lf 1378164161762451474) (lf 8043744292016778559552) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 104576584825608357357961290) (lf 1004411580903374904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284664) (lf 1098959680724369428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 7895909108658213191704) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 1044909887320743944) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564843680) (lf 115455096979538) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1958111) (lf 1044926379994775590) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 8855301932278463594524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638077577) (lf 1004423673115541524) (lf 15638077577) (lf 15638077577)) (node (lf 1925227) (lf 9002812823478508863496) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 945870276460675120) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 9002902918560800620594) (lf 1204357)) (node (lf 8117414157133615890572) (lf 1490998) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416439435) (lf 1004411579561197604) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 909801898767892488) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 100067236438150) (lf 8265069182209072152622) (lf 100067236438150) (lf 100067236438150)) (node (lf 14430134419) (lf 101161445556272) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 765693307761541140) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697043081) (lf 8264843985735028801552) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 9150593980134220103758) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1098983325056270396) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 1044925280483147812) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945329673) (lf 113259898847256) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1004411577950584844) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 120953527591004) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 1044928579018031146) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 909828285704781880) (lf 9463472261)) (node (lf 1237135) (lf 138550679928886) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929465358) (lf 1044940127917113380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 738667310608580620) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206980094371930122) (lf 3342691) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12684976293) (lf 123157785346106) (lf 12684976293) (lf 12684976293)) (node (lf 16376365204) (lf 127556167467056) (lf 16376365204) (lf 16376365204)) (node (lf 16577880247) (lf 7305739396888977145876) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 9297942718657935556624) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262908952) (lf 14965997631) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 139103053766813) (lf 1098987168514957382) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 7674692301558441803812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302635278472) (lf 8265123213309972791320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557171361) (lf 1098955282677751820) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798631) (lf 666607514862911496) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 936846584397054000) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 8117504244514963456060) (lf 4765048839)) (node (lf 6510092321) (lf 136353267253326) (lf 6510092321) (lf 6510092321)) (node (lf 62127843434513) (lf 1004411579695415334) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 7674647252368028483596) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 123159932829786) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 105015306551346) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 909808495837659156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321931657363) (lf 9298023783451228373008) (lf 86321931657363) (lf 86321931657363)) (node (lf 32439015923739) (lf 1004403881100640264) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 114362027802704) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 90167201955876) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 7600842270470639566876) (lf 14698373275) (lf 14698373275)) (node (lf 1468229558850871302) (lf 1004406080929234964) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13282196226605860044900) (lf 7674611221371986198536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 936852081955274800) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188963496839159814) (lf 3244369) (lf 1098987168515063878) (lf 1188963496839159814)) (node (lf 160535408844804) (lf 102266258800686) (lf 160535408844804) (lf 160535408844804)) (node (lf 1974481) (lf 1004403883382341674) (lf 1974481) (lf 1974481)) (node (lf 16443662515) (lf 990868891083964428) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 3416479) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 8265123235300205346880) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 105015709204536) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 747687705345048612) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 1245208) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 1098953083654496264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1044957723190165586) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 6936804525309719674918) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 8043708243428550230044) (lf 121506572230805) (lf 121506572230805)) (node (lf 15570960520) (lf 81371108990996) (lf 15570960520) (lf 15570960520)) (node (lf 7315742763) (lf 7674674271766769500168) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 1098992666072973360) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 80273610948740) (lf 3162419) (lf 9002956961756329164850) (lf 80273610948740)) (node (lf 778273) (lf 1753174) (lf 778273) (lf 778273)) (node (lf 14027415693) (lf 936838887815766052) (lf 14027415693) (lf 14027415693)) (node (lf 7449927727) (lf 1098953083654602760) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 1035927981531652230) (lf 9298140893534214635566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953375891) (lf 122608834625584) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 846758097833033748) (lf 16980549861) (lf 16980549861))) (node (node (lf 936828446616682632) (lf 105562780467216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 9150566962934502342742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305453124927516) (lf 1004417079401119814) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558125) (lf 7674647265562168016932) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252200188107210760) (lf 131951596797976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 945832893937762316) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 127550597431391) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 801734199408476202) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 945857082723811384) (lf 11074117765)) (node (lf 1826959) (lf 136351925076026) (lf 1826959) (lf 1826959)) (node (lf 131405666967755) (lf 90167202013220) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926084186217) (lf 7674593209172499939340) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940491) (lf 3309929) (lf 9731940491) (lf 9731940491)) (node (lf 12617859236) (lf 123158187999296) (lf 12617859236) (lf 12617859236)) (node (lf 65426781003847) (lf 7248535600) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 828743701202665492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 113259361976336) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 666607518017028104) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304989) (lf 111057050468426) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975708) (lf 891802892078989348) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 95667980976156) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 1004392886789505044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 9002677715489687502856) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 1098976173398310960) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 8560235109484052758588) (lf 13355786375)) (node (lf 15100813469) (lf 136353804124246) (lf 15100813469) (lf 15100813469)) (node (lf 1513271052884099088) (lf 122606687289382) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541456) (lf 828739303156154380) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3154239499) (lf 3309941) (lf 3154239499) (lf 3154239499)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956297302) (lf 1044940128856637490) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554745) (lf 9002956945263654748180) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537345173) (lf 8043744265628499492880) (lf 10537345173) (lf 10537345173)) (node (lf 103916399648939) (lf 909801897895477256) (lf 103916399648939) (lf 103916399648939)) (node (lf 106389051217826615441096736) (lf 1004423677142073424) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105535) (lf 765703199339659302) (lf 2105535) (lf 2105535))) (node (node (lf 51129237069837) (lf 113260167282716) (lf 51129237069837) (lf 51129237069837)) (node (lf 15503843527) (lf 936830092729516052) (lf 15503843527) (lf 15503843527)) (node (lf 1621361844068098148) (lf 846751500763267080) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490073) (lf 103361341259824) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9731907717) (lf 3277139) (lf 9003002014245277368400) (lf 9731907717)) (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 16175079633) (lf 122606955724842) (lf 16175079633) (lf 16175079633)) (node (lf 16846315699) (lf 6789140490831622602772) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053122240658) (lf 9298167925027583557696) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003542139035) (lf 101162318291000) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332443) (lf 765702102512386084) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159239) (lf 119856968712216) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 860277698176778252) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 120952655151192) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 8560226090190170095654) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 9298122869240100470812) (lf 103914654638229) (lf 103914654638229)) (node (lf 1486246157188972619) (lf 860280998322323492) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846250187) (lf 8560117987306438590472) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 134148203937840) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 134148204101680) (lf 155653)) (node (lf 121508719730837) (lf 105564793733166) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698537163) (lf 860285396368900132) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930661) (lf 7674692286165279014920) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1006739467) (lf 3490135) (lf 127550597431384) (lf 1006739467)) (node (lf 1324087980348203014) (lf 8264961095818015064110) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1522279352254513235) (lf 122606955888682) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 13724936103172250681444) (lf 6789149498030877360148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398537) (lf 5756068777307456864272) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772698647) (lf 8855401038958056620110) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 990896933999181884) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 846766893926055972) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1004396184787566604) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 7248478271) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1098969576329019430) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 73733) (lf 3506487) (lf 1098976173398786098) (lf 73733)) (node (lf 1319055) (lf 2064508) (lf 1319055) (lf 1319055)) (node (lf 120960239353996) (lf 1004418176631062564) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194319) (lf 7674512144379207122956) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 102266795671606) (lf 11745452171) (lf 11745452171)) (node (lf 14832787605) (lf 122609640030256) (lf 14832787605) (lf 14832787605)) (node (lf 7986798647) (lf 1044916484390125588) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 9298239994716249522262) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 122608834773062) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 7674674287159932289060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101715631349909) (lf 9150449835259330035736) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 990868890211549196) (lf 1581121) (lf 1581121)) (node (lf 134155989721252) (lf 134148204101727) (lf 134155989721252) (lf 134155989721252)) (node (lf 3260675) (lf 8560226092389193351210) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1044936275868319800) (lf 1543577607)) (node (lf 4362346525) (lf 131954281152576) (lf 4362346525) (lf 4362346525)) (node (lf 8191291231262545068174) (lf 1004396186532397094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129454063665) (lf 936825693676109836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537279629) (lf 3342701) (lf 10537279629) (lf 10537279629)) (node (lf 1433647) (lf 123159127523406) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 860288695843356722) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 7453331363877431509012) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 860278797419986952) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 1044946171204460618) (lf 1826911) (lf 1826911)) (node (lf 1153060609204125884) (lf 909817291930681380) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361547) (lf 117658213859356) (lf 10537361547) (lf 10537361547)) (node (lf 21744091140) (lf 105013292957716) (lf 21744091140) (lf 21744091140)) (node (lf 16577781927) (lf 738665111585325064) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 945857082320945200) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 1098981670956761148) (lf 13356032135)) (node (lf 15100813457) (lf 131956428636256) (lf 15100813457) (lf 15100813457)) (node (lf 14027448465) (lf 122606687453222) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 936825694213242892) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 3449251) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 9298239979323086733370) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1099000916571226162) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 990873289130475540) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910035) (lf 85772107743256) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393243) (lf 122604674023432) (lf 138001394393243) (lf 138001394393243)) (node (lf 1013431976714698912) (lf 1098992666073096272) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023663) (lf 846767993437683750) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 7896071240443822080028) (lf 51131384569869) (lf 51131384569869)) (node (lf 15638077639) (lf 81370236518420) (lf 15638077639) (lf 15638077639)) (node (lf 16712016101) (lf 6789203534629336137736) (lf 16712016101) (lf 16712016101)) (node (lf 3522845) (lf 1098987168514752560) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1161938600137375748) (lf 3244331) (lf 846774593728774194) (lf 1161938600137375748)) (node (lf 8117414157133615939732) (lf 131953073193006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698504331) (lf 1004403882979688484) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441600868458) (lf 8560136001704948105224) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 100617059360903) (lf 8265006131814288850990) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421138) (lf 122607492284464) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1675407239156768868) (lf 6789167512429386874900) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 114908697059469) (lf 6420169578360718196752) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 8855419053356566134862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1044957721713770556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 945846087204601892) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188949) (lf 100065759117336) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980123837) (lf 1004400582834143244) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 134153237332056) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 936842186350526506) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 846777892263657528) (lf 2483200005)) (node (lf 1269903) (lf 117659958689846) (lf 1269903) (lf 1269903)) (node (lf 44535523139655) (lf 990896932388569124) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 3195235) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15771984011) (lf 136351656640566) (lf 15771984011) (lf 15771984011)) (node (lf 14765670548) (lf 120959097602096) (lf 14765670548) (lf 14765670548)) (node (lf 16712130775) (lf 801722104780570644) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 7895990169053459496976) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 122606552866852) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 1044957722384859206) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 828752498637864996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 720660063086346376) (lf 8265105198911463276568) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96718788228421268288241696) (lf 1044957718492545036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 6936606350433440595976) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1098971775352274986) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 891816087560699964) (lf 4764852231)) (node (lf 6509830169) (lf 119860592590926) (lf 6509830169) (lf 6509830169)) (node (lf 1712209) (lf 1004400584578973734) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991730552880) (lf 1044912086343614476) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537246853) (lf 3441009) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 123159664394326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108007568553951382) (lf 936846585403932722) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 9002857866071852417044) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243006692703223812) (lf 8043645186436697161744) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67624059232307) (lf 801715506838388744) (lf 67624059232307) (lf 67624059232307)) (node (lf 778319) (lf 1099000918181838922) (lf 778319) (lf 778319)) (node (lf 974943) (lf 936838889694953508) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 136349911810076) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 828743699524943892) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 765686706665242632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 101162317971504) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 9003056046445689634876) (lf 9739988966106397196292)) (node (lf 19596091396) (lf 138554572243056) (lf 19596091396) (lf 19596091396)) (node (lf 123709085573265) (lf 122606955397162) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 990868890010189836) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 3219847) (lf 11745222795) (lf 11745222795)) (node (lf 1378164162030886930) (lf 8265105220901695832128) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 104575551798932480008470554) (lf 1004413779926663224) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1121531563521933496) (lf 747687701318516772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 8264843990133075312664) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1044957718224109576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 122609640079442) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 91266713255974) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 9150449837458353291292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15570960582) (lf 1044916484390510612) (lf 15570960582) (lf 15570960582)) (node (lf 7449976939) (lf 6936804508817045258248) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 114355115524144) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 9002920932959310135346) (lf 1138823)) (node (lf 270363) (lf 1523770) (lf 270363) (lf 270363)) (node (lf 129206509461643) (lf 909832139095752740) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211047) (lf 936823496532164616) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 3539291) (lf 10403029131) (lf 10403029131)) (node (lf 126456052433063) (lf 8265105211006091182126) (lf 126456052433063) (lf 126456052433063)) (node (lf 16309248211) (lf 122607894986800) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028069) (lf 9002776801278559600660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114909770817677) (lf 95667175669776) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802102669479) (lf 9150666037728258162766) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 1099000917242314812) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 90167201628196) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846101) (lf 117657945423896) (lf 48932092846101) (lf 48932092846101)) (node (lf 532543) (lf 909804096918732812) (lf 532543) (lf 532543)) (node (lf 893029) (lf 122610311331932) (lf 893029) (lf 893029)) (node (lf 17249018049) (lf 93465736511530) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 936849883469054008) (lf 10000343173)) (node (lf 1564823) (lf 117660227125306) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929432590) (lf 1044925280483532836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 8560027917512914272268) (lf 1974385) (lf 1974385))) (node (node (lf 1206980094170578948) (lf 3178857) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11476967565) (lf 131953878499386) (lf 11476967565) (lf 11476967565)) (node (lf 1761367) (lf 127550328922160) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7453313349478921994260) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 100065222246416) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 12818571352) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843421) (lf 1099000917913403462) (lf 1843421) (lf 1843421)) (node (lf 141304224719037) (lf 8560136017098110894116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828750302635262088) (lf 9150566928849641881624) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 141300197728441) (lf 1099000914021089292) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 97862440861744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 8560226102284798001212) (lf 9597689991)) (node (lf 10805813401) (lf 138552290541646) (lf 10805813401) (lf 10805813401)) (node (lf 62128917192721) (lf 1004413778718703654) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 801717706734059532) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973575) (lf 3539313) (lf 1140973575) (lf 1140973575)) (node (lf 855780147877691534) (lf 131956025983066) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348761) (lf 122607492595762) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 9002920916466635718676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268876947) (lf 7896134284241535614992) (lf 10268876947) (lf 10268876947)) (node (lf 67623924949035) (lf 846751500964691976) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 114355585351760) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 1044925280752042020) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229559387742214) (lf 891794096455729172) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1621357445551800420) (lf 765686710691774472) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326229) (lf 103359999082544) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188963496839159812) (lf 3162451) (lf 1044949469739286608) (lf 1188963496839159812)) (node (lf 160535408844804) (lf 105564793733166) (lf 160535408844804) (lf 160535408844804)) (node (lf 1712273) (lf 1004411579963850794) (lf 1712273) (lf 1712273)) (node (lf 16577880275) (lf 1098955282677858316) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 3506557) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 9298140903429819285568) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 122607895248952) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 765702099828031524) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429659287) (lf 105563317338136) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 1099000913752653832) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 122609640243282) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 828753596807315494) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 8043744272225569259548) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 122605479493652) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 7748461248061741924360) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 115455969345584) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1089541) (lf 3195187) (lf 97863783350322) (lf 1089541)) (node (lf 778267) (lf 1785946) (lf 778267) (lf 778267)) (node (lf 14832722061) (lf 936838888822538276) (lf 14832722061) (lf 14832722061)) (node (lf 7449731119) (lf 6051198665889813790732) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 8855446057362144362542) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 111063492804656) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 936830091722620948) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 936836693155233932) (lf 113259361976336) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 9298140915524447191126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 945864779774967878) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 801730899531415588) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 84122774184073) (lf 136349643374616) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581247) (lf 1004418175020449804) (lf 1581247) (lf 1581247)) (node (lf 827429) (lf 127558314983528) (lf 827429) (lf 827429)) (node (lf 3162371) (lf 9002812842170206535722) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 990893079266000952) (lf 11074183301)) (node (lf 8191210140627507527822) (lf 138550948364346) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858267791) (lf 122606553235492) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 747674511205515276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246859) (lf 3178861) (lf 10537246859) (lf 10537246859)) (node (lf 11409850508) (lf 131954281152576) (lf 11409850508) (lf 11409850508)) (node (lf 47834326425623) (lf 14966161456) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 8117396136133673811988) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 117657408552976) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897432) (lf 1004384089891045384) (lf 105565532897432) (lf 105565532897432)) (node (lf 2072797) (lf 122609103208522) (lf 2072797) (lf 2072797)) (node (lf 1153060609606975676) (lf 891802893421166628) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644179) (lf 1277980) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231151776) (lf 860278798225293332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 738665108900970504) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 846777889042399280) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 945859283089244220) (lf 11208351879)) (node (lf 10805780625) (lf 138552827412566) (lf 10805780625) (lf 10805780625)) (node (lf 1513271053890756624) (lf 990896932522786854) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731804368) (lf 7674692288364302270476) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301723147) (lf 3252619) (lf 5301723147) (lf 5301723147)) (node (lf 35737416622097) (lf 138554572243056) (lf 35737416622097) (lf 35737416622097)) (node (lf 1549291054346977304) (lf 1044932977064927282) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 136905775456441) (lf 990873288056700948) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876933) (lf 8855401004873196158992) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648923) (lf 936823495659749384) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 1044949469739343952) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 7674611237864660615206) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 117658213859356) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165191) (lf 1004417076045676564) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803303) (lf 936823494652854280) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 1098981670956531760) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10268778629) (lf 3342675) (lf 9003056057440805912656) (lf 10268778629)) (node (lf 30239724199943) (lf 131953073193006) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101206673) (lf 990896932791222314) (lf 15101206673) (lf 15101206673)) (node (lf 16309182643) (lf 6936714443421567451156) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143082815497) (lf 3408255) (lf 18143082815497) (lf 18143082815497)) (node (lf 133053390676114) (lf 9150666030031676768320) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003407855819) (lf 122607895412792) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 8560054952304818077732) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 123155503644696) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 738667311078342668) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 122610311200856) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 936839989206581286) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 8855446047466539712540) (lf 121506840682637) (lf 121506840682637)) (node (lf 1486237360290619402) (lf 1004396186398179364) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846250155) (lf 828737105475076104) (lf 16846250155) (lf 16846250155)) (node (lf 3326245) (lf 120953527566384) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 828760193877082162) (lf 90119)) (node (lf 121508719730829) (lf 113261375242286) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772278987) (lf 801730900001177636) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 7748479262460251439112) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812045835) (lf 3178841) (lf 134148204101720) (lf 1812045835)) (node (lf 1324114368627269638) (lf 9297978763947629002798) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1522266157846519826) (lf 1098971775352168490) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1675407239156768882) (lf 747678909252026388) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 82209907429036952849072140) (lf 83572547584016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424767508519) (lf 9150548944137946316878) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 1004423675799896124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 891802890870849572) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945346069) (lf 7895990173451506008088) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091067) (lf 105012756086796) (lf 16980091067) (lf 16980091067)) (node (lf 133056612319460) (lf 12818677848) (lf 133056612319460) (lf 133056612319460)) (node (lf 8657838145) (lf 828755793683021866) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 7674692312553558081592) (lf 1409392645)) (node (lf 1564833) (lf 102266795671606) (lf 1564833) (lf 1564833)) (node (lf 14765605004) (lf 105014367027236) (lf 14765605004) (lf 14765605004)) (node (lf 16175194287) (lf 666609716570521612) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 16443400341) (lf 12818513968) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 81371108605972) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 138548129792016) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 9298239996915272777818) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 990900776048754758) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 7748461263454904713252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715094446217) (lf 7896134288639582126104) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222010417) (lf 1004423672578670604) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 134155384815724) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 936842188229836842) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 1098979471933669432) (lf 2617319431)) (node (lf 6509830173) (lf 136352327729216) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125297806) (lf 105014500917286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991999184944) (lf 945832893065068556) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10537279629) (lf 3211631) (lf 10537279629) (lf 10537279629)) (node (lf 26941189349415) (lf 136353267253326) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 1004403883919212594) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 846758099712180244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496403) (lf 9297996761853464100880) (lf 15944596496403) (lf 15944596496403)) (node (lf 136352328261784) (lf 1004393985495842824) (lf 136352328261784) (lf 136352328261784)) (node (lf 794719) (lf 1044957722653294666) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 936838888352776228) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 119857237147676) (lf 12550643867) (lf 12550643867)) (node (lf 21744091140) (lf 122605479002132) (lf 21744091140) (lf 21744091140)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 101160975794224) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 8560280145480326545468) (lf 7305658333200028598407)) (node (lf 15101075617) (lf 136354475212896) (lf 15101075617) (lf 15101075617)) (node (lf 15101206735) (lf 1098983323579875366) (lf 15101206735) (lf 15101206735)) (node (lf 7986896979) (lf 8560226075896518934540) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 3506553) (lf 9731956871) (lf 9731956871)) (node (lf 63225878470707) (lf 7896134310629814681664) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072694859) (lf 860290895269298232) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284712) (lf 9003001981259928535060) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910023) (lf 85772107743256) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 990866691188293640) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 1099000918584492112) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 936839987327270950) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 8043645193033766928412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027382921) (lf 122605479329812) (lf 14027382921) (lf 14027382921)) (node (lf 16712081641) (lf 6936777487219280986120) (lf 16712081641) (lf 16712081641)) (node (lf 3359007) (lf 111056580591664) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 9002857882564526833714) (lf 1106053)) (node (lf 8117414157133615939724) (lf 136351119769646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15772246155) (lf 860290893927120932) (lf 15772246155) (lf 15772246155)) (node (lf 1639378441399517284) (lf 846751503984590856) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 127005875364007) (lf 9150449847353957941294) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 101159298072624) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 6936741465019331723284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697059465) (lf 85771570872336) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 9150566958536455831630) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 105015977803836) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 90165859450916) (lf 16846250171) (lf 16846250171))) (node (node (lf 48930482233365) (lf 102264782405656) (lf 48930482233365) (lf 48930482233365)) (node (lf 16980091037) (lf 1004403881369075724) (lf 16980091037) (lf 16980091037)) (node (lf 860261) (lf 134155384815704) (lf 860261) (lf 860261)) (node (lf 17249050817) (lf 93464394334250) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 172037) (lf 3391803) (lf 9002857885863061717048) (lf 172037)) (node (lf 1564827) (lf 123157516910646) (lf 1564827) (lf 1564827)) (node (lf 61028331806795) (lf 990882084351082532) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 6789140486433576091660) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 138550679928886) (lf 102816082649227) (lf 102816082649227)) (node (lf 16376283284) (lf 120952655151152) (lf 16376283284) (lf 16376283284)) (node (lf 16712130743) (lf 9002812830075578630164) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 8043564121643404345360) (lf 5570453523) (lf 5570453523)) (node (lf 1405158271937331224) (lf 122606687084582) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16980353243) (lf 108858899685446) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 9002839860469435924516) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828750302635278484) (lf 8855401009271242670104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96718788228421268288176160) (lf 76973062479884) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274535) (lf 7674476113383164837896) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 828760191729549360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 7748542341442337062972) (lf 2617434119)) (node (lf 4362346513) (lf 123159127523406) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192783) (lf 860288695038050342) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 76973062094860) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122137102) (lf 131955757547606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553853078) (lf 1004417078058942514) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 891794097328144404) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1243008891726479364) (lf 8265006115321614434320) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 33539064422427) (lf 1004400582565707784) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 945870277333106768) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 9002947946860493013028) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 138548935098396) (lf 12550627467) (lf 12550627467)) (node (lf 1468229559387799623) (lf 828743701672427540) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 66528037642341) (lf 6789167505832317108232) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 1098979471933243440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188959098322862084) (lf 3539279) (lf 1098981670956924988) (lf 1188959098322862084)) (node (lf 19596607525) (lf 138555109113976) (lf 19596607525) (lf 19596607525)) (node (lf 132505178595473) (lf 860285396771553322) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 76973062422540) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 3375485) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 8855401031261475225664) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 1004417078461595704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 7674593222366639472676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893331) (lf 8855139800492854706200) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 105012488142856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1004423677276291154) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 1098969576328527910) (lf 1827007) (lf 1827007))) (node (node (lf 86322065875085) (lf 9298023790048298139676) (lf 86322065875085) (lf 86322065875085)) (node (lf 13960265864) (lf 1044957719029415956) (lf 13960265864) (lf 13960265864)) (node (lf 8255283307) (lf 7305739390291907379208) (lf 8255283307) (lf 8255283307)) (node (lf 3490079) (lf 1044949469739221040) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 936846586276347954) (lf 1204359)) (node (lf 270359) (lf 1572928) (lf 270359) (lf 270359)) (node (lf 1053962173398212746) (lf 909817291058266148) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584211023) (lf 74774039166984) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 3244381) (lf 11476770955) (lf 11476770955)) (node (lf 126455515504774) (lf 8855401021365870575662) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698569875) (lf 105015977410608) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 801722100888240148) (lf 16980582645) (lf 16980582645))) (node (node (lf 114909770817673) (lf 1179664) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617327796375) (lf 8265123247394833252438) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 1004413780866187334) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 1098968476816900132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48932092846089) (lf 119856968712216) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 1004413776973873164) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 1099000919389798492) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 1098971775351783466) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 8560226100085774745656) (lf 11074084997)) (node (lf 1826967) (lf 119859250413626) (lf 1826967) (lf 1826967)) (node (lf 100949364644899552838074382) (lf 1044957720103157796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 738667311950757900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206980094371930116) (lf 3211625) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12684976269) (lf 138550948364346) (lf 12684976269) (lf 12684976269)) (node (lf 48934106587207) (lf 7248273456) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 7674674278363839266836) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 102264245534736) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 127558314950719) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 936859779543466058) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 846766897147379748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1946378259) (lf 8855446045267516456984) (lf 1946378259) (lf 1946378259)) (node (lf 869299194305118368) (lf 860277698713649172) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 6936642379230459625480) (lf 16040927463) (lf 16040927463)) (node (lf 3260681) (lf 1044932977064558640) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 936852083834486844) (lf 10134560903)) (node (lf 10805813393) (lf 123159664394326) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890756686) (lf 1004417077253636134) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663541480) (lf 9002812825677532119052) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 3178869) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 138553095848026) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882073) (lf 990896933328093234) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955257345633878072) (lf 9002947938064399990804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537312403) (lf 8043708236831480463376) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 891787499385962504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 122609505861712) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 9003056033251550101540) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511622) (lf 1004411578487455764) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621361843598311524) (lf 801715503818473480) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375385) (lf 990895278289027120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9731907719) (lf 3195219) (lf 114356457766992) (lf 9731907719)) (node (lf 15369281669) (lf 113261375242286) (lf 15369281669) (lf 15369281669)) (node (lf 15101206673) (lf 1004417077522071594) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102266796662930) (lf 8855446067257749012544) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733439131) (lf 1004423675531460664) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 7453250307880231714852) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 113259898847256) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 666609717040283660) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 1099000918718709842) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 8560136018197622521894) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730843) (lf 8265105201110486532124) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829979639883) (lf 860278799299035172) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 828737104132898824) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 127550328864816) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 872488965) (lf 3277107) (lf 1098976173398622258) (lf 872488965)) (node (lf 86441664369572614215221262) (lf 1835104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832771213) (lf 1004417077119418404) (lf 14832771213) (lf 14832771213)) (node (lf 110620845065368920025317422) (lf 666609713886167052) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 1342130966160039946) (lf 9150593962542034059310) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 133605361344659) (lf 122609103093808) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 945837291111579668) (lf 8121147507) (lf 8121147507))) (node (node (lf 936836693155217544) (lf 117657408552976) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287716380) (lf 1004418178912763974) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366109) (lf 9002812838871671652388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101715094462613) (lf 138548666662936) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564859) (lf 105012756414476) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 1099005860212703327) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 828755795830571050) (lf 3187075) (lf 3187075)))) (node (node (node (lf 738671712145571973) (lf 3473729) (lf 1044936275599753272) (lf 738671712145571973)) (node (lf 1318945) (lf 113262583201856) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 1098983323445657636) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 801717702841729036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246859) (lf 3195245) (lf 10537246859) (lf 10537246859)) (node (lf 12617859212) (lf 136352327729216) (lf 12617859212) (lf 12617859212)) (node (lf 65426781003799) (lf 134153237332016) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295513) (lf 8560117993903508357140) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161240211) (lf 119856431841296) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 860277697908342792) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 990902975072010314) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345000124) (lf 7674755351953225105444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107127827) (lf 100066027552796) (lf 6107127827) (lf 6107127827)) (node (lf 1153027620231119008) (lf 747678908379611156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 6789140484234552836104) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 891813885987192880) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 990895278289256508) (lf 13355835527)) (node (lf 12953329817) (lf 123159932829786) (lf 12953329817) (lf 12953329817)) (node (lf 1712335) (lf 1004423674323501094) (lf 1712335) (lf 1712335)) (node (lf 140753663492304) (lf 846753701665669132) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 3154239495) (lf 3375481) (lf 3154239495) (lf 3154239495)) (node (lf 62126769446959) (lf 8265105215404137693238) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549304248486510616) (lf 1044957721042681906) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956283625) (lf 1044916484390453268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312389) (lf 9150593946049359642640) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393267) (lf 945830694914506760) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 1044957723055947856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 765703203366191142) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 123155772080156) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503909063) (lf 945837291984273428) (lf 15503909063) (lf 15503909063)) (node (lf 16175145191) (lf 74772696662024) (lf 16175145191) (lf 16175145191)) (node (lf 3391773) (lf 990900775847247920) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10268844169) (lf 3359063) (lf 1098992666073202768) (lf 10268844169)) (node (lf 56628540203047) (lf 138550143057966) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 1004423674591936554) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 7674584206371291693076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175837705) (lf 3441023) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 9298239982621621616704) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 120410684874907) (lf 1099000916973879352) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 765702103854563364) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 131951596797976) (lf 14429905047) (lf 14429905047)) (node (lf 12953559227) (lf 1004392886252634124) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 127556167467096) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 91266713583654) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719763613) (lf 9298239962830412316700) (lf 121508719763613) (lf 121508719763613)) (node (lf 1486246156383641610) (lf 105014366699556) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15772246187) (lf 9002839845076273135624) (lf 15772246187) (lf 15772246187)) (node (lf 3162407) (lf 1098999263142838320) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p31746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2292887c38d0e79442612983b0a1bb0e7c38790438c421dc281dc551073e1c443b850338bc21b9a109c67d02820bea108c2110442084a803c579226a183a460c125029d22de2da805307a9214e3fa87b391da1eca3d5c6270cb51e7e429879f207e1fec3d5884f0b423ca4018912090a71e7c81f85a122391ffe23e90e48f4701941f8479f8ffe37dc012879f2066162482083c510961e8c46085f122663f1a404c41f07e51bc638387708ddb1bc43aa86ec8fef1e2c39d47a1a24e1fda3cfc8090ffe37dc88f90430b1215f489088471092212c3cf87a10f46214c45b88c1200e40f481d8417223240d4820871f0c7a4374303503ba00e447c3ff912110961e8c44b903b1d76138c81e90430b96410438f851f03c2396c20d83f2a077138c803903d223e410c404912110961e8c44b88490f421ecc423879f10ea172c2d29109024244c409b848b207544263ff8df7223e410c01e904100361c7c020851f00e2075c0c181608faf21fc47d87d6a00f448442487a110e214ac40487ff1bee15f420b8419083a10ac82090351cb6040431e845a901316241e0904110961e8c3e088470f3e22ac42988090ffe37dc04c8e5b01463e7c0418019223e410c2f99109227e40d48039119221d44ee38f860ea213007c08080b08fff1ffc2c483c1108e1e7c40491091cb6025c89d8f9ea283433c423513ba23e410c89d8665200e15dc3ff8083003244fe2bf913ea213447c821913b0cca401c2bb85750ffe020c00c85890afe0f04423879f101244247cf913f854244f61a482fca21300ac884513ba0821ffc2c483c1108e212c3cf87a3115644ec460903301463e7c2f985790c1616b431e903107ce40d289dd13b0be2162445583e7206216b42bc513ba06a16242f8863d0c16162489cc8c10f46212c1e051378af244d645e88eb115544ce31f860aa263198c332903b0282401a13ac02904e944be31e91258be2182a3ffc7ff1e52448e018858922070f2485ac84f0f5609ce3fd82728fff1ffc88f9043006e410400d9103208216248918e5b05720ad48148f9f0e4217cc30488bd11821e7c3d1881b109643fc1e48ebb216a04d4803512380560f2442587a31182183430587210be640a41598f9ea23717cc30550b18e421832405c255035d1ffe88d90410ffe40a4405802b0572396a405d11b20821ffc8148f290052396c40582b71f3d202e88d80591eea410402d90310b5a01047e382c7101643123ffc589223e410c02080591eea016c81885ad002e446c8918f9f0be61c843ff879f21611ffe2f980030afe1ffc404881b05120a8485a830106920bfc8035123a236448c0188f28a247446c0159130a237448c88d8f29224a3e7c8979131856a396a897d1251f3e448c88d8f2900b640c42d68041002e16241e288470f3e214c1e9842b0b1241041e2884b0f46230444b911f208615f488485f12066105c27182b320521c84306863d206a106481e81e50a3d44262c483c5108e1e7c45590410af244b43328721200e44248145125a24601647ba911b1e52410402d90310b5a010488f90430b1217cc89285f3057240a47e387210c7e0b1c3048287215622f2896c3c52257183c894c84b224f237446051259cb602241e288470f3e202414f82c71f8d448e3fd87ab109e44862c483c6a23f16242d18f290062444c2d1911d9e5200c488dc58904e144662158439206216b402483d28f4f1e9c46c868aa22f0a8488ac8090f3e211c1e451138ff644463d5884f0791443e17285890af633cc33285790b5a16bc8188f7500ca0f8c14c910d8d7205fc18f510b81fe02c2884c57f220f0d6c17e485f90be23ac42351059bee03fc7e351038c7e3f1a880c1a3033a08f287fc59921fb00bc1e450fb8b3609d287cc6b902fe133287bc663024e122a87ac7f90fa323243e847e9843e223c47987e8a1e71b6436f8770a1e305ac350819b0daa43be3ed88a711cd43b623190eb8c4a196a874c62705b5439e3828508a1cb153c2b550e38b7a0c4c308c06105311836308856f0c19438632f81a502c1197e86c823d033e058232cc6590eae197a86fc5f10c1d43762b985d4a1b7001486a50d9826604c411e50d7903623ac46b44478c62111a3a2c3a30c620b6a16cc3a305b1112e2aa863108951d0e3a187530e89435633282ea900f155422347af8f5e201a42dc89b10b542b68568808a1a723ec46550d191d6217a867c79f10a5433600090cb8b5e0a1a85ac00521693bde2f985f11ded4326475880890c3215443050c78be642c2862c003218717cc14f50c18e42183a85fc175047920ae3d7882aa17b139425b8b0090f71e9c43d50bb8b5a0f4a85cc7a1116d42de2eb85750d0942d61a5866505d9207e3d3881e90ab1e8442a50b38d8a3942858c8bd0c1d42be42f90ad91d622f2405c80b050d2006476880085ab0e8c16a480b900223b440550ab91d61ffa413c7ff11d6209a406c8dd101942a62d785d6a14f228c3e4c8d10f9105f60bc817d003542960bd81770035428e0b8816f00350ef61ce83bca1431c140e48508a13f035c16e8108a13b019414c48ef905a23ec47743af872a0eba84dc13505f5426622f83e2a12f19143219044a12b04d4849c67305f54246111822b041d423e112822d041d423684686430c7a3f62846cfdb0c8a41aa498c2df05c624c2845c2530759) (ReplayFast.packedGroup 6 0x135c87850438042456a819c5932275240e1ca911c9203096490748ff873e47d229bc54f0a6d23f6012918e91f71c0c82148f9873646921b6c3a306d923ce1ca916691e300bc8bb481b8bea206a476c7990cb523ae2a4912091cb00b487d48dd805e2302468c6ab2065229e2c8827087630e541d842cd87360b3244dc24f213d157e2a3855e861b0e6418642cf87360b3a165c39b0595224e1ca908a875b0e541d643ab872a0eaa1d4c3950751211601783c289db152427644f18a9213c2219c54d086513ae2a484ea8fd721143f54843908a210a41ac8451069206642288188f9b21143e6421f914e087a3f1c8a70fc521b6453886c906f229c44947cb914e1f2a3edc8a70fb5003641b800c8ffb20dc3fe47c7906e1f1a3ddc8370f751ea644d87a88f8b226c3e248cf91a2233a435c8d110d5220e472888291b323cc478488f91e6223a417c8f3105d22be47d88ae8f5b23ec3d6488d91f6223243fc8fb10fd219e47d8866905b23ec41648c99192236244cc8c91131222e464888a912f237444b487391ba21ca431c8dd10c51f0646e87c08c3f23b430f488991da2222438c8ed10e120a64768828915723ac455479d91d61e7243ac8eb10e91d464818750918f23f43a848b392021d42458c8ff0ea122be47c87508c3f231c30f4579915e15e2456c8ad0af122ae45585788fe322cc2bc47ef916215e210fc7ef043d1fb63f6821e8fd71fc410f47e78fd6087a3d6c7e7043d00363d6800c8f531ea400647a58f4a00323cec79d00190d5e1cb835686b30e5c1ac44ef8a9213ba260c54b0981130e2a584c2898b152c26244378a9a10da21ac54d086915762a3855c8ab7151c2ad4ea384a63a8a873c55121cd15ae2a7856a877f099c1df51878aa6461a8d6c39f235945362e3914ca2cb09448b251098f0e44228bfc5f522fd485e131916aa2ab19f48aa42758b2e09d288fc551223d43a61d190e8a14314cc85042d787460b5a282c5510a0911162aa84448887155422144498aaa112218ec3a106390c861d0832086470e841914373873e0dca1b5c39f06d513462a984d0899f154c26744cd8aa6133218dc3a106350c7e1d0831e8993154c26444cb8aa6132a1dcc39d07710eee1ce83ba876f0e741db45678a9e159a286c5510a1914262a885088a0f1544283450b8aa2142a2b2c54f0ac9158e2a785628ad3153c2b452158b46456287cc55321f144361d0910ca427167c34e52118c4e1972907c0c722d5483609282eb22c2053a905c05d052d48260cc920791421f6647287d8a40b056c0d6520388ea046a900c2d501e203a404051ff88e61eaa1e3c3c7029d47f609391c8a3f7167c8fcc5e923ef160c34e4885914e2212411c8e51045435e86b82eaa3eb0a8c1b551f3838e08228f8c1df1b6147be1498295001e15ec13c51ed8d120f248f5c84f11b547a609291c8a3cf09641de51e5867e478e12f83bca3c301748ee82968f4701643d151df80ca171c1f151dd81e203b400d4ea38a8e1e1c2ae45378a6e159a725cea31fae077c72551db82ea470a8ecc1b903cd1f9642287e4a37f094c8df45618a8e15828ebc6230c42161a8eac3a102e60c6a8e9c8a111c7239447151d18b7a17a28e7c059239b00d404051cb823e211a8e4c02f029a0f1e8b983c6a38f071405e8208a38b1e2c39e51c38aa61ad41ef84cea38309840d751bf8a8e1e1c2ae9119075d46f62ff858686df0e7c1b751bb844208ac0d551b9806e01640404813906e204a8dbd1b1236546d600b8080a367016414c51b18b8a17043b8436d85460db28d7c25503552a3e1708a8ea35b1c1c1b750438f16410a8d5c5ad0092175c03891a991761ee644d87b8a34f16f414a51a581ae0b3a1b8c39f06e1468e1cf870706e146860e3820ea33f095c062811c85b70e8c16d519d873a09641db519b8b1e175a8ccc2d7232f18bc3158586a32b12dc26f519381120a822b5c47b0f2e15aa8c8c3f321320fc21dfc79b077d463e2c783c68877105c21d8428957f2afc6ec81011c812afe08181051b552ab674c8dd903263f1a4c8c991157e2a9c1968aac957f0c9c1958abe932326744c683291321463601e8160a3171d743a986eea3131ddc394518782ea13328c2c39f0cde19cc1b9518380560f128c0c221045606b28bfc091054145f633884aca22f16542f980890056445a427c89b109d45ee110822b036545e62d1869ca1eb43d40a647d391361f4a8bbc1e122eb43fc460917390a21f5641b87d4a13b171c84e51718f1e1d028b7c79b04ce0ef28b6c61907360b8406b82cca2d703a408e51698f1e0ef28b3c77b075945962a3878308aa157a8b1c26307790f162ca83c4a183164c8605161823e1f3a8afc5550aa60f8a8abc79b22ad457636e86e50ee1456e0c9814c9037024414f411f91d6206a08dc11f044a046a8acc03d04f1455e2a782670ad506d62ca859920fd06c60d88223036945560a084a086170e641855153804a0f1403687b38f662122884c3952211454601283c4a29f017c07a83e2a29b0c3c84e514b80364294179831ea29320e440ac8fb1029451e44f87df91e61f7a869c64d21a6219a8a2c7030e02161a8a1c39d0f2a0cdc1df513f873a0efa89ac59f0dc617a2898c263023d44860dd84f0888f155407a8446a23f1c2424a8508a23b151c12991090abe446642088a5914e)) (q (ReplayFast.packedGroup 6 0x94038938d8f660f0a9c5c1d30e22142291dc77924754e2607280e7003549e693c83b086af06e437c8356a3470e1c8d1456984ce15a29c3c6b706454e163bc85110abd1ffe13287fea2771e4c89d530d84a21144986538382d61a84261529f86f64a7a9bcc32b26f14e0619581690d460c32822d381208a1b2484453818d8a1b348234e2783c6079471342178d424df447388a5110a158410b84c2a40f0934903537f849a066a9bec6a10da54de60b49378827704fc09d823ca6f7123c26453798efe093426c9206a40b1d5c89f41c7873e071c11e4b15838e0dc2589c40b0a15257e12a80bf240925664ac8b2912c2114458a495992b211542298b1292b3257c2278958a6ef18c407a8448a64b16641e491eb0d094be699283c887130e2497c527584a649d294ec6ff25394dd6127916d0f0a205441c83b0a6e714f49b8c40508414bee45792faa6df429c083536d81e20a3416d536b82aa057400d5369891e13329b3c04705114d9624b84aca6a318c49a8536384660c8a9b0c2e10c954cfe99f81e6886710cc435c86b11454d7e2388564a6bb0344104535b826a0bda9acc17f099d4d5e0ba84cea477157491d8728a6ab0b6c1468342a6a7477416d45078a0e123c3ae8508a6a303d416d534f8a7e056c1c5934d81a2084205fc53f045605c40b79285019a02fa283c48f0a0e1334206817ca6970e2c1de534788e24d1a9a4c01702c14d1e29a8564a68310149a0416d82da1a9c9125345839a08f29a1c7e303cd15a63cd8568a6831d4c3ab850b045a201a570c6f90dee2b823f0c1090fc2079a47bc8f703d14cfe3f18832a53f06e437c929f03d14cf6295850aa6770fd40538422a6730a9416c533782ea469299ac837106522b68cd90b9115906f60de8356a6130dfc984533386fe0ef2925c0f524954cc601583c9265f02c4996c7c710a1496e92d83c8a65721441e453298542011c993c7a910214c962eb9323a17221228d0c0d1234148a601a922900354c860d38035263f48a4040531da476157298dc47f095d4c663cb8562a62f10142b2856304421d4c28544b9906e06ec37b821f097213ba935c25324d54c5685190a506854c4e12a820ea623223c44f530f875e07a43f18840a61b0364083530b8f161eaa984d2d305460ef4110822525a14c1e3af92a290ff21fc44e8560a60b0a34177801a8f4b059c0b282eb103e1e92966c1b925994c0e0e181c500354b361bd92cca603098c8b452ff8392083a3f6c7c90fd94bf64478868a5f7232c32552f9838e468a97bc25502b6460410452f58386055c10652f38eaa1d743a048c58f8e2312978c6b10ee14bbe30e84328cef19dc3b852ed84b24bae3cc83bca5d3187416647f58bae42e43fa52e78eae0b6a972c84125c722942b052e1891e14243ae84cca5bf0a7415f522381ae186491152dd85464a8c11691a2a5b70df43bd83aea5b3090c96b861b86f6186a96bc5170ef2157a96ac78f23c54b4e15187530eae0dc411692a2a5a34a8c3af8370a59f06e4966c6f906b142fe2a990bea597236441d52c9906e13ba963c15902a6006a962c86d11654b0e3cd85668f7f02d42eb90b90f7d4b0629d92bf84b6159292ad2550c954af62479186a507117c94152078ac2481c0cd40cd819a057c10552bb87ea10ca29cc78d0a72158a95cc59d220700c488152b7875a494c0cd52b5a14a0c8221ac0e308694ace3c6853908e2158a910d221020d1a9606180bb0035186e37c81b9072e145c3bc82470a8e227444f882d0fbe23641ac835703ce07a4395872921f602242f98665024a182c45e90c9023e22ac14f82eb0d4a186c45752b184ba0462957c45505c649aa956c173063d499630b9264a55711c48ab52a985ba035c953c3af24f2041a952c0e925470a8c16c52a18a6a158a94fc72b11ef1f9447b529d838213c294dc2b105794a66074919ea52f089411981aca52b05cc190529380b20a5a948c29706454a3e2de8296a51b18948ef464f8f2e193a945c61708654a260dd85150dee13c2943c2750f42183a942c25502b6082a941c405088d4a060e987110a1549fe1ec84490eca133a3a3c0c90239193e133913a8c93193c3a38648a4fb091493dc785075d49e63e58840a4ef03a416c52758f0e0eba939c03704f149c605383f5084d49be34d873aa4db03a4926526b8f0e499c1d75269836205cc19f5267a232157a932c0d90865498e467864ca4c347ac1e0525f819210a292ec7050a15235642188d4a4b71e74423525984ca11dc2b45257806e48ba92ad24f0ac1494e3ed8840a4a3157c927c8a511a5493631382d8a49718c416c524990ce10d2923d2210c991f863e487e0a48b21ec426524386fe0bf2920c6f709dd48fe11981b2a47b1574395923b91b2227a91cd165246f429c084523588e619621dfc39d077d48ce1e48813909e1fba3f8c8130fe148c601e922f8b4209e2916c8af113948ae3d6889ca453015402b823ca44f097c89f5225843e22ca911c1070c9648863e688d4a43f1894224521d802a02028f6c59923d9486e28784b2a433095490240bf817e006a907c681096547d63128654a34b0f6426751998dee23aa8bbc5991e2d459e3bc915b8a2e15728a5c62705ad44ee23890e4a24320d4454511d828219f417e50fb8e52164c39550f18742452a85bc58d216d427e1d19198a117) (ReplayFast.packedGroup 6 0x19ac2454b7b832601c259fc00b05d92ac61708286955f167401883c8903b17cc30743418f021b4c1d88285908623a213fc207180a2dec40e827f176e303c2cd839f07460a145fd834b06810a166078125156109fe1cf881d181e081c6028b7b050a302c13f8bfb0696166c1d18341a89229ca13fd4330bd62ffc13f86650cd64fc461f427f98721654607859b07420e7413f8c3f167e0d043718c330b5e44dc899427f8b361d8c3ad83a107461a04390873d14fe401c13f8aae985b15c41e44c218b2a00bc8964bbd8f020ec2558d433187217ac2ca8ab0903b081c1428c0b177a20745db4bbd987216541d0839d067a2cfe2cd8183034e2cfca018047065d20765bd881d11860e7c1ce82b718722fec2ca85f301a20e44414c7150c1d2076017884f078a30e2025c08d00960032142c2850b2a30e2400c125005e05348b082ea850b30146168bb7050a060c192875b07421da41ce94090b360c0c2538c21025e368a142cbb7064a1d6c3b48285025e30842538c3f184e1bac633432f87921ecc0384285976e166c1818b7b050a0cbc6d18c3e865f166c181866517790a162cd83030002368c61f90db103a20044148bff050a0cbc16383a717f60adc6074da3894e308433582eb23960f02616cc05024a47240ca8c26977b0bac8888820840f4ae46d18bbd040e2dea558c02f073e0e741e4885110961f54893814f0c1e0df4258c37b1561081e9e0839f07420e8c1ce82f726b60be400c8bb70b0a19cc1588c3f17f612c4a268391040e512c616871f1871513661f8bb70e2a512e61c85f3287b50f4461860e89630e7c2c283a305622fec2cd8c0f096251261638bfe89630e7c1d1839d14e629d4258837906ee29fc2a089d0a88f0e8c1ce83a714e9368e2cc839f074216549dc8da2a88b0f24a21d1290c1551061038390a87f0f249228488a87b213c87f543b808e5002a1cc39f07424ee2a1bc5f30c1e0dec8bf5435873e0e849ad5433873e0e8c9f65431808e01c2a17c6c70d1150b642888a78ffa229aa15c5f3206550a604584e50801509e13787a10c1550962d6863d0ba9508e2d6941ea8431b342eb541f8c8a1752a0ec1950299506e0118270a7cf17cc2f88c8127ce350aa0cc5d5282f22eca0ac84f0781504e2d685d4a823504446153e9a7d222faa08c7c527d5218643083fea7a320443e293b68b37166c9e8859b07420e8c8d3540f80e21edc3e8814ca81b049c0a6540b8e3e437a9e6c725279950263758990a80f4e3403754058be21654392912ca80700c40128b3ea80300941e487b300dd1fc62fa87f122fd4ffe012885110921eec85c80710656466a9fed11111754f469b093d107e11f9e41187e68ba742e42e953fb825e1e729fcc84d0cca31729d7d3af14254fde0248070a7eb1b1c51153f38b0a1a729d4c18327514fc62538c208ff30e841ce87f8a7df01240c88070a7db025c15853eb811202c29f4d0b90ba94f9e1cf83a327cb17fc05182b0a7c7221445953e18046229a9efc5f311554f762fa83fe904b4b8c41253db89b22c5a9ecc1270cc612229e9c58d27a54f5e43d88588feb16443fa88a6a7ab0e841ce833ca7a719949e153d187420e8c14dc5c700ca0a6a9e7c5e70dcd4f362cb82710f42437a9e5c19700e14f262d683cea78f18f430553c5812217d420053c38d8a1a229e0c39f07420bfe0a0867d05fd18268938608a77f11e408e4a7d957a0b7453e53bd8b1644ca9ddc227045e14fc10553b98ce60be255bc377156d4ede04480b4a76b17cc8c953b38f8e21441e251138b2227660189113114d275e4ec89d706f2278a9d6c6c514454ea635e8340a74f01241ea539f8b5a466a633c6c914453186335812f0911313e4cc8c47932e14444cf4bf78e2a075c1c84bbd873e0e8417c82f70afe2d1600982788ff34e9c19f459b8b360e84509459ba75a4ea45fb8c4f0ff216442cd939e8ff30e841ce8c4f067a2d140d38bbd188e4ea45fb802d030605343e887f904e1312e3328688988f0e7c1d08121024a0bdc6254b4587420e7c113839d189e0cf411a81ad26b6312c9d68b45188e31843718c670cca4ea45fb859b00461af413887f918bb23243444c47a7522fdc01183a1073a313c19e81830746229c50b8a010ff61ee403a82dd188d313e9d6875b0ed21bac62793b3073a4ebc9d682350eb6089c3b486ef0366317450f83eb21c931769d6815b0d2e12a44de8a250a2e31729d9c39d189e4ebc11a8227035d4ebe4b98327142d4ea611a8227275248542d18bbd04f200dc5a293b1275e313a9d8c235044e0e841ce93a4a7534eb43ad876927524ec437383a1073a0cf411a82270b4249cc0d653b1a7522ef49d682350eb6089c3b48c4f0dd2168413c8037168a4ebe0d5819112e54eb61d0839d14460cfc62793ab8652285a9d4cc6707420e7401e82790b4231849d38a23067e1b1c62753a78eb61da437353a5835a0cf29d1c0372743168c13c539f98c21b8c633536187420e8c02c8292a43f18649b0446f88de487a9c1c4d727054d761cb86f9115d4a9e112822d26b919ee3c2824f05c64a9a33bc67b0ced1cae37c872aa673006c8ee933884db00b4136539d8d261a6c8cb539b844a201a9ccc0e325dd15e643d8578a72f05d40d653958eaa1d9432b5393813a024c211443384a203642198560a723097c1db538f808e))) (q (q (ReplayFast.packedGroup 6 0x367213ed4a5108e21d41fb818304fa00e44fd816104020fe24fdc835094e35cc090813519f10fe66ce850f0ec21d642a785531a1a1d043928b2101a227ea13ec5510a1e12b42a988350ce2128400b83f717de064c5b68033030609f4089808084fb154428784ad0aa620d433884a100322fbc8aa8cdf024a00bc3b5823b046e153c3b385551abe15645818b1707da477c6d18c630646160456f84171a8e0fe43ce827d05b62a526d0c0530b6a0f4a67cccdf0cd61222217c6f70ef213541268875024e061c24480dd0cce1fac4548751085e4e1241acd83106a36843ac87670dce4b3c6338cf8a59f00c461b802b175a0fdc0c1875904520ae41de8346a25713a40e08d47293a10746418d9d222e2eb24dac24d0efe1574448d1d30da920d61fb854f0aa620d4a358d82906b368441a866323d920d66d085990792213446485530aa235cc8aa8cdf0cca360c34483f709ae1364a3b46698cca1f542cc88dd024a1a2c3448241037619a417682eb0a2a13bc1bd81691122225441188350fd64e0402592ce933b153c2a9855109ae4f6a1ffc16b049a13543bc92090ab90fde4da8d471b3a17c41fb8d9107fe35cc2728879133a3684331848b00160014200911190be0f124cec99d222230da43cc5f110f221ec431884d0802000c1e2499d933a48545f75111933a2fbc1fb8d9107fe35cc4da8d4709ca36742ca85f100620f14423884b21a221d48938401176e024466f8c830ce604d417e835b1a1a2b1e392860e933b0fdc6c883ff1ae626d46a384e51b3a17c40178127078a211c42890d10faa50a42008149175a02440f18c83056e34321ffcd9d0aa615448aa8cdf07fe2fbc017812522220f121ffc3f71b2236742ca89b51a8e17c42538da10e3e44ac1e043f787ee35cc2528ac717dd0fde4da8d4707ee022c5d694a5108e36742ca85f128f20ffc5f784a91b42198c45585a7083e40ca1ffc3f70016000c88894a487ef529442390d11b3a26d46a385f1133a08dc114840107ee2fbc5638d731b060ffc0d64ac7805e529442887d50aa615448aa8ac719bd0ffea3c83ff096e357c1f38d2c87ef26d46a38d9d0be2529442390d108021654a3c87590ece12942548d731b061b9c6d08483090212dc1fb8d2d004a22ac5b685a7294f016c8af54a59b3a42d62ca83c087ff36742ca94790906120485a8b6d07fe527e42383c087ff36742ca89b51a8e17c486883ff085a34b402d915f0b4e22aa85acd9d0b2a26d46a385f10aa615540129151108e43441ff842d1a5a477c63180470f391e9e3d3884c958f04940a643f78aaa154ca3c84b71a5a477c63188750cc626d46a3899d09161e74020804722be2db42d381a7115633e41fb86c9158d26d62a985510aaa527464189b51ae642d45f78137094a129c2508d911b4216142cc841701322eb401583c91096449ca158d9ca91b161425050b58aa615444da8d7322aa337c09289b31b3926d6a3c85550aa226d45d6841b0132105c2c090338aa615546c18da3291926d6a4e89b517de367485a949f2066364254dc2df153540ce64185f3242a3684a509032a9471654896549f936a2fbc6ce949f28f15286461884f2305527ea4e8c830be6154c2aa84a90832360c6d08595230612dc33188471a5a22ac2d38da2a16b42d461b42738f8a09caa4ec5510aaa526e05185ff082d42d66ce80290b2e42d48c15499826a525e33982fc936b26d46ce54958fa2522642683c2a597009c0939173230526d609389b38b2a47224cecd8328f226746d089b30b3226d426983c1109a232434485530aa212043328d7322aa337a4dac54f13312676a44899c81c31f44426884481bb0374070879c9367153c2a889b328f21d643b38d830dce26d2393d2cb0e4d524e2a9855122a9524600c8017026a457c66f8581176e105c2728d46989f165c88149b589a626d24cec99d0ec21d6439d8d910a9e1544627499d9b2251e42a785511332265c288899f0d2e26742698d82a91f04d41c282fca91b12dc696548b8b324722a44c4a909462fbc6b9802f290f049ca42c8452223444442852e981c64ba24fdd4810aa615444fd5483a49e157a4fdcb1d0a2627eaa40c5530aa2144428b89f4a2e745cc0a4547f89ba22264448848a8fb498c1d8547b8f0611548b2924fa49e1932a3cc553143551de2a78553159951d60239152a4c7498c41f5473858e0a1aa38c5530aa219843318b9d28df04dc250546d8a9e154c0a6946b89b251a626b8acca8cf154c2a88121024e04945ce8b8d0cfa1282a32c135231930fe33281250792211c428884d023e1f5461f4ab186020baa037c5d5156201baa31cb9323be2e0a86dc71103a60dc246dc59911ae236c08f884f21b60f22a30c5f128bf1654a2246698cd21be4176545d84be0cec89f545b88d21122378c78b0de1516699185d4a8af163ca1054558b1a4f0aa29c053050d51462de930e8f871f443e1544f8f221b9c3b28654a89b122400483d4a8971c142825449811602c2a19c12d2813021c3ce54038b5e011c14353f1811617c41ff530f861e0a628b0c5af26cd44de18782faa2231f540a64da387c6016c1f947f3825e0bb43f9827097f70e7c1ce820517f530fe46482ed11ba0dec3454c0f858e329a605d2b904fd1fce08f87f2980b09149874bb7825e2eda137c59d04dd2fee39c8390976f) (ReplayFast.packedGroup 6 0x48544ff4a9b8eb21d9c37749ff93fe2ed46d38d970e4a0ae468a49ff93fe1c7c3918bb1057234424ffcba71b2a1c8415c8d06914f0bec1b947f189ca33b23f2c7e10e3a061c3b587590cae1f9445387f11b2a18fc56e48a78ed608ec3ac82290aa22c9c31f8bb105720ad41de82d915362bd23f8c7e50aa6154456e863f0c8a2ec46968d6305720ad420d8d11190a352c4539155164a3384330834b0b1e1fc23f2c54f0aa22e2465e8cb105720ad42c58c9918da27fc64f841b01a21f9465049ff8be6437c04888bd219243448bf84010696139464694931949229e6a584e51ae91f9631e8b2b13fd1f865f58bf50e3a2de40c3876b0ec208ec3ac822905720ad40648bd30e822f1c16c8657077a1c9431f8aff15460b744b1471d8fc21c740c38d5f0fca52745e185f30b16460c4259127278e10645ee47e58e3a357c3f0949d1786061c641858b07ea2fac0158d8325f11c766af88a70fc252740c3871d17fa1f946188d9d188600ac2f980890b1644b41e49117108e21441a488750f8e526405a8c090a2a2edc2538c248fcb52745fe85f30b1600ac1e4884b224e10649e38c1e8e3b061c3f08d5f0e3a31d43f2949d09522b846444c77832e4e3a570c58b00560f2442490b9293a1b1420c8c770c7a176a3f2c1871abe162c01587e10e3a0f24425912710a21f1c42390c918f6143c3ac85450ece154404485f3095236449da80b1225a4edc30588ab0dce0e5c1a48ae103720dec12186370c7616ac0f387e50ea131ee252858b293a15dc330802b0792211c8648c7b0cc619ac2548ce5191204d489e93b498f7162c01583c91096449c9e384191aa131d62528c751ada198c2548d8e98eb527463d858b0be6460c42388ab0b5e16b45b64b21a646466a38ec187293a35f438e802b0b16154c2aa83c9109242e497c939f0b5e31d48ef8c44915b1c7c342471d9afa061c38e85750b1600ac97c471d9afa061c2f980890b16151401588ad0b5216ac2d78b21079244b488b884710a2212c38e8719072e43243e391270ea20a7c9f59133103223e2456c5f30b1622b2819c8132305360e2f980890056162c2a785450aa215548968d9107921c7438c869f108e214442590c90f8e449c9da829f276e4fac9e3860b072e145428b80d70c6e2c2c96292ee9afb52740c38d830d8a31ec6be8d9da94250aa6c1c187293a48546c14d918be6162c1e48847109622ac89385cd0c15360e2c58c8900560f242f9884b224e44cc6614d5f830e163c0158187114e0f245fa8d5f187935ce33186889abf48546af8da69a5b154c2aa85af0b5a34b2595cb270a262caa453c029030e16449958029114e061a66fc13502c11f8601581870fc2337c2c683c91abf212485c8d8b0aa61554362919b273e16bc6964d4d885a368266fc3f719be1f842548da68fc3337c1fb81870fc212a46a68d4719851f860c387e10b1615cc2f88c9f1a7a18fc8c186c50ba7174c42447e1830e162c3f08c9f0c7e510c8c147e187ee337c0c3858b094a143c04583c928c21f844238851109618f431f863700d243443e39127194a4fc42009449016a430427480d901fa0fc40f383cb24921f723f0c08b0b160f24a30884710a2212c31e863f21a21f1c8938ca527e21004a2480b5218213a406c82430fc1351e31f94609a5b34c48ef8c649a1b16bc2d68cf997f2477c60947ed8fda042266fcbf517b2061c01594610c7e2f1a641c5530aaa16bc2d68bc123be2f5a61bcc370d8e1b1467a4c379b1e1b3467f4bef8aee15cca2643cd89060f343ce4bada3be0fc25b6c5530aaa316c8ef8d24966f154c2aa8c6923be34d2592c5530aa251ba590c5530aaa16bc2d68c5f23be34a256fc5530aaa477c62f83e7008e2da2566c02b116302d43e3932a906b13945db47e9826a0bf21fbc0a7084d09f62c883c9038300a4a164187830e0fdc2a785530aa2360c56584d515a5061e13e8bad005620d41fb83c310a21f543fe81871b2212a42518bef1ae6360c0c9812716da51b4511869904de49cc61b418f8ce6441a0c3c27d175a00ac0c383c310a21f1c045883509ca35cc2538bef03c202d20c3c27d175a00ac41a8d47293a320c04481871ae6129c2518bef1b2207841e188510f8e02d20c3c27d175a351ca4e8c83011200ac41a83f7166e15144588d9109522fbc6c1818f030e049c6ce83c5108e21443ce87c7011200ac88b80b50162070437f88eb01aa1fa2458c27d175a5274641808900560f0c42887c71b3a16542f980b50a2a44b232ac1e1276d14869d993b684fb09f46c144818d9e10be47188b087f321eca44427d84fa364429e883507ee09f46c883f9108e36742ca84a31ae61dac3ac854f0aa2107420f8d471abe19542f8842f09aa40cc2d388ab09022b4a217c54f07f2211c43a883509522fbc2518d73024e00bc1fb8b370aa6121c8958521085e2b32290c5530aaa2b02217c12710ea121c2a98545085e113c59243f9906a12a44228bee84fb20d41fb81830aa21554a52884710ea09f41fc8521094e00e46b984b71a5a52440b0452187ee09f426a84d7294a21443ea850f0aa615445f784ad22aa148466f49fb83c6053a290c8350a9e154446e8a230d2e2b4c28a8ada87f30fdc13e84d5294a213444c88510faa143c2a9855103ae14841fc8bef095a00bc8aa88c119bd0fe61008d0d0e4a)) (q (ReplayFast.packedGroup 6 0xc2e351830a9a2b0e14688c2a321b534360e4850899f31d943af867f23ad33de1158223041533862fb8416886f017c11e40e381c6187421b4ca5a42a45642d087f8994319dc17e4c9b8aaa03ac11e419984960662646c5130ab920d62698834990b0e349804c758c52161a480c479120131a6292931698cb0b8406b845526de4592481c7871205317e13392c2988b1e243734b898aa24d125c2c79528b92cde0dd824703d121fe11d8229277d20d63bf937c8dd31dfc126887f270515e655885cb0b1e2cdc38e87e1164e129c5c28579174630ac6c58d6d19aa00c433592330bd617c45958d3c8af32e142e58b37164e129c3f0871d0b1e1ba42bc8b8d173a2dfc335812f096e00c4a1f4579970a172c59b8b27094e1ba43f0858f09d20f2c55883ed07e231142bc80310792211c424887521722e242538ab123361b342548cf119da331c41a8cf68af330246128c3d183212dc335812f0be215e25f7c87509112e4e25b8c60970b172c59b8b270fc21c742749095061e2fbc5c9858f15622dfc5c7803117092e4e37483cb0b962cdc3f08b2709d2425418784a717de163c5588c45172630346788cfd19da00c425b85f10792211c86790d107aa001c20084e5095233da5c9c6e90796172c59b87e1164e129c2749095061e31145f787670eb21bbc62f8c2518322e4c27284a91861317e366858f156200c497c4bef8b1e440c6154b3797de2cdc2c78c5f23d2335262fcb370b1e524c8fe8d6c98b70cd40d74bef97de1ba42c7802f07922cdc5588847219e0f5400491c897df2fbc25186e90b1e00bc1e4884921722ac425b8ca50baa18fc6ba4bef828a2fbc25685530aa2315633884a097df2cdc2c78b838242472259bc58f005e0f2442490b9166e2e0c655863f1b152e0e374858f005e0f2442490b91706135c9cf4b838dd251dc2c7802f0792212485c84d9273d2cbe339869c93ef0acc16c46fb8b46195601d827889d3316c2a884e90aa6455462686e90b1e172c37d83c9109a232432a884921722cbc59393d318d204945588c55094627dc8e4858f09ae4be24fbcc5f0792212c89388510faa211c86890cf07aa001c00489f703ae053a4fbc54f0aa6319486f85f12902100428a89f6965f2ac42538c7523351bee01780310fc22fe2274c58f0dd22ac462c84b709d221dc43d8855109a0f54365c001079113a63748c59096e163c2e5865518aa2cbc558854517de2e0c38e802701160f24093884710a221242448487219e1f1c85c86670df613a41ea83cf00a201342188c65016a077410f88b30d9618ec2e84bef8dd20f2c2e583ed096e163c32a8c5515620f0442390cf21a20f545f780070802139420f8c5e8cab1ba41e585cb190a19522bcc5790911321620c83ec8cab172c37483cb188a2e0c32a871c988b106c1f6465598be527462286e90796172c1f6858f005e0f2420d885117061f1c32a4c83824a199486b93d298eb31a43628c5a98930a8c8d14b6d8afe09e2410c02127dd1ba62c786e9168e312462b85cb0fc220845b691c898af154c2aa8cf898931ba45a38beb804650b447e4b6d83262db2410c127024a2fac644867d19191ba637488212226304a5f5c5530aa2048409384a119111ba62a9855523be0f9c62b86e90c8a3122374c5cb0dd22c9c2c7802f0792212485c8b3795621752374c5550aa6477c1f38c570dd216042e581450e3a1f8463a8bf918ca2cac018863d28c23152410c6e90af649ca374c7590ece172ca538821191a2fac6428c8318264e8c3748b36990720846468beb190a2ac42c8803116da2e1636692f89173049ca0e4821a94e314c02c82370ece0b94410831f05311ba636386e914452086a538c5323664a4c45c911318264e8c59b858d18a619946418821109e43f245ccc5315621dac11d85cb0e3a1f845938c7518262e242c88c9b05b2346ca4e8b851a62345c45c9127225d2faea538bea993f12842574c99802e0bea646c5530aaa3232558c5ad0b5e2ac45b64c8386020c3c665812505d531ee01783c9108e047c09282eb27024722558c5ad0b5e2ac463d8b3697d7314c02c930e956316b42d7856d0aea169c2a9855117d632248aa84a70ce2320c250802f0242005c1e491c922be211c0c98c5316b2332c08f8ab123652fae2b6857517d612a46418127005e47241e4884710ea122426a854f143d2fae23f856d0b9612b40a287e122062faa304c6091095323666591df189932262a9855518b2477c68f4b478aa615545ac91df168d31ee34085ad0b5e1d643b385cb18f532162a9855519d6477c6284c7b8dce4eb45b64c758aa61554a314c6d807203440b04beb8aa615546864bd98a9e154c5cbcb97176351a44cc4b9789a613644ca4b938aa6154436684b716352e260d38113239d2e162c8941e965715442aa8099082d2c9e3f08bbb0fcb444c0c347e1830e1f843f289ff1906163c5fa841d083e2f645ee863d27d244ba4ffc7e10fca27fc20f85530aaa368c2bd915893ff107c1f647e58fc21c740c38b791762162c3f28b9309522ed4a388ba30d8a27fc31f8b888fcb2ec40c385530aaa477c5c1858b09522ed4a38949f0b5e162c45587e50be22e14a4e8b9695c3433c45b49ff8b5a12945ce8ba3096e174445a90cf10ea2fbc45547e58b164f7a3f0c7610eb21f843f292150e751f963f0871d0fca) (q (ReplayFast.packedGroup 6 0xb8c1708a7492a31d7c3ab910e926724cc16f8962929703dc09d492d92a2252c496495d92860b7c49c495192a20b8416e8aee92a32a2c1718a969297252c16f895c926325444988afd05ba2a82498c931151d25464a88960929f29ec57b894f05c22a3264fc52b193d25464988950a9971d94a658c74a8df0aec1de8097044253f2972c1370955313e88e949909592c8e1ee8066963f44fc1118320953f41dc6278f46953311e42114a958a2e4b924dbc2a9014911b613280eb08da04724d7d02d0c7e40aa4d0d497223a12ba4c5c78107591bfe1cb86fe931351bc4c489a1136d262626c84d7163d261e4c3898b152a26244d0c4d3135d262e4c38a9f1646262a4c3ca99152a262426989a105be261a54ac4d909ae2a5254cca9f1316135454c55078b7e0f8aa82d0570c7e4152a81c4752a012ca65948abca8871e04a2154fd8ebe0adc1b789b8a9d71654a1d548fa91e51929acc59526b13bc677d82c71de14efe24984cca0eb05042664af5a0ea1914321908492d3094c123824d12d126e62fc82b0934b088c9df40e781ce05ec033498b931626e24d1c57b29f9262e4d282df131526264db8989134527be4f7851315e9262616f898895e3268c12089e895db19cca754a9995320b7c5784a9595da2a52a80c0c9023553fe15f836f056151de1239476a9fb15f43194aa98d422aa2a7dc59528012ca64f0837715692be61b98390953f2ca457c82df153d29ee56c82df14f52bb658f82df15d953e63399178a9ef1db43b58093812a024c11e54f5801e004407b54f3827a0d7417b54f185fa0c8aa77c4ad096619c434e54ed826e0582a75d4c5095d53a60bf94c50645539e2958504a9b3088ca6c48ef91de1caa37fc5470dfe3232a72c32b14e1538e44288408303015c0c054e18a56447a686c52d1a19537e3ab8765279d4e0e2c185850c651f5e3eb9382a9bb0c7c18e817b052d536e349875f0eae4d52a6cc2330239535e11083bc818f095c063446588fe4e0a063c0eb018e119408e54d584664da2a69c03902c1534629f8210a99f16dc2f454cd86ae0dec0dc933ea9970f64a5c4c758c5a31d276fcee10c7e3b7a686c4951a19532624884cca98f1a442c354c58cfa161aa61c491095d53061f18063064552fe33e84aea97b05f426754bb8922461aa5cc491099152de24890f8a96b09842b5531b828a4c6aa59c0f704791cb612389108ab709340b4855a8daf1dd439686d6a63b14fc21452e5a63a1caa904c32d25c923860b58779240d1cb6470872c8ab748242ad54b182fe0c8aa57c1a707e552b60b48a2d82d628b2a55c24d0492248252dc77f14d5216e26a8a5a8fb7216ca1f40b782d21df49bc937f0c8a1f6c47380b6a95314942b154a584421422751c51706fa3a8a9c0c4712541499e0b49206861705a418548938f0e499c44948258efe2092262c6a10989238646c88e0904b09349c084d910493eae86c81808dab1a8c19586d49f0704f411e4d7d9afa190c7c182c71f5552862279378a9231c5c45743d78b6a0f5aa40c17f0641514e8648d5ea87f16d4a2948f38446133a41dc13d287d09ce122837d11e50856447883a83db14fc9424029805209cc9f541eb83d608540f654778a2e360c8a381eca8e3477c8a782d4a8df2ca44dc8b2389aa2c8a9c2c45115b145ae8b59384a8db028c211546b94462aac195899aa12f248c48e9039889e248281bd097207218fc81b4a4592fe29141938a30a8d304ec2575385a70a047295bc24b256d518e88e8322a8bb124c00d545b8a5e1ceaa2cc065052d515e3d98074a89b3d4431f8f52a8870eb414286d4a87f0d7417e542f8a56123c2555075a0ea18fc83b542d8eea50ae3518169244950a6871823ca84f016402b8322a84b1dfc12684d90ac1507e42887bb27ed507689483c490b7201442d88b6a7df507432193eea83b3d543228f4ca7df18fc7a553e9820a5002972c24b25c94f7e29f84b2a7b748242b052e589b24b929e3d0d902c14efe1198118a70b03ac3194ea39d46446444952e58f0e4b94449537584c644fa9b0c5af24dd4d660249400a45b1b1c84346ff8dfe48b29aac53d0e754d2e09d84a0912322442b040b78d461b52059c0b7000602ca8e9d1d30ac110be21786d4a68b03a416a532b844208b408c531782720bea980c25704114be62b993bca5df16bc2ea88b5117642ac42790cda19a0f2296dc665024a0bb296bc02b259f51641e452c5801602d2961c12521a932661878c99261d4abe46f86d280df23f4023884710a2212485587bb217201ba954c1c3028549be2c792f8a493165ca1347f38cd61fca10bc4d3042d48ce0789354a4470b84911443b8bee10ea8dbc58d285d22b62c988aca347162c9e3443388a210ca05fc223017d44f612792a8a2674d848db4c8d848e3232632c25118c92cde2898b368dd3134c374512f8b1e43f2378c39f0de144b62d79456a25700ac1e451078b16509286fc59521bd435e1719374819b14fc06650c38a7a49ba850c251255d3e963cc913e9ef71894a2d435786f60d5a6c8c24525b5360e12392d68a6f1e3429b48938f0e224a634c46118d127fe0a289fe88df03ac2374c638aa24282274c4e918c535f67d282c71ef5358e110822d0239357e04490c29a9716641e44d3d881203bc2224d318d724d62696c5b70b721dc268bc2592695) (ReplayFast.packedGroup 6 0x4d1c13089a904ca255c96089f322ae2ba43a7821d04360df429a93810f261e5c2598b0f161a051419682e31316191c420871f2685532e9a38223099e1d549c0549f8a9a15242a58223044a470c58083db0c5a1122891c5470a921534585854b162e115c2268c1729961124119956b234a1d9435884431af7101c2c344d184661342384c7090e1a161a693c0eb08912ee62dc86b10b0d21c645f88710b1a2ee2438c8bf0b1a21c46c44b678a9a15245b34cb58a9a152c2a38b071606321e3c98562982f15342a4854b0a8e2c5c1ec8b0a88b3191465d4457917e162422c887108ad2ee6ac7854d0a8e56025b3c857219e218c42383fd00060f22438c54b0a8e1b141e0888909b5115e2a685470782212443884570c7a362222cc8bf177232d42d08d2710a22d9c3fe845916e22d04018958916be12944728b3a88b32124438884721a215342a38c872b0e1164080912316fa107460b4d6b894a2e6a693c58922a22dc45a0803107892d9e42688991a4e2dc428c8b669a4f213444c8589190e1464ac88105195d321eac98c87020a32ea65ac58916d656440828cb4977322fc2c49599177215342a383c1109221c422b86431969300602d83ec977356642c4854d0a963004020805b0782211c42690cf10ea22641e895950a32347469384a5177130062c4949f10ea5654acc95970b122ee401a808103060f0442688991116152c2a384dd0a3235ec2528d6a977356642d0854d0a8e4ae45dc90ff109221c422b86431801566695c9593ab26366aacbc0f90b125642acac5490a96198c24255938b4230eaac8c54d0a8e1164ac7c873078114662a485470a31563604c801aab17025c00d55898a92152c33195890789146638f8518ab13491424255878a9a15242f883faa79315342a593c8ab0b222c26e55838a92152c0938486ab0318f422b557f826e006aabec04907a1321e2a68547155e21cc22c48bf917e4ae462048bfaafa2ecc660854d0a8e0ad46438da50be6190c2ca860b117e115aabeccc1020600ac2a6854708b221c442483c51b4955ee33582eaaa87150caa155798f1e0ee29ffc5f108014d9e2d78047108e4ffc8559366aaef145c1be90a0aaeb1e0c2af5573a4e615ec949489384a6224aab8c3a10d5e1dc29cdd39b0ac955be1308564aadb1d5c224556b8d6a133aab4c49323b94cd699a92cca67f06e499f92cca85350a487455678cf219d43b855658b7a0a6222ec45d10e721cc42555638cde19b43b84a97849e1e0454b83b0aac31c3c2ff837099eb1e443d54cf399ea33cc11e555f8d561aa42c35279849e49e2aaec6ad0dcd556e356955987b24694aabc233089149e693c8108aa1b0b8ca8644c582d6135c26253758f2a4dd2929d2532a1955562f095548ac31e0c2b055558bca451239dc7890e75158612884550ac144261969108aaa71a3c62240758d5a133a039c075000201caaa8c5c30ee1553e8c0820aa58f1e4c2b341c582b2054c1d191dd047a0714963554d8036477402c82daaa97291c49282e314d5235612788d498ab12cc62a84ac875f093c1d75549a4f2041aaa3c1730355551629d825b26bd19ee229867aaa870e3c3a155418ebe1d4c32b553f8bbe178c8a2553d8a7a1d0aa31c17f1a6243e4a2c9462aa7742347e955398ebe1d4c32d52e982e60d1a2bcd2e9273221b440b41518af2061a0a5c151000a052aa41c783048e520aa9bc9bb13960b7c4e04afb83c2079474d44b1938212c45244af393d22bec28a8af2aa6b00841e4551b8b1e44aa548c59d2a3509261248a90a9931ac4a64430b86560c2aa5cc6b1297110d630e8434aa6700946a547ff8f261ffa686c7091a1952ee35894baa9031ae4a4054598b8e516225cc54909714dce22f93728f4b05a43d25531805e518245fc871117d54be9be86c90d9a400aa96c4f703a953a6a7490f8aa57068411e4bb19762299aa94d2b91e15549e1ec8d30aa4b08ac28455238a32225e44b884a95c32b8442340af801602ba928c02f006239fa51bc1bb037228da2e0c5c1052925e63c192510c95216e42d898109a625e242dc4d910b554862d094ceaa3f26940d648d591aa49eaa84ca43145e0ca453348d591aa54229eec09127b9547601591ec9eaf16647ab551b8b2a163c7aa55198b820a5aa8bc02523d945de2ce917690f321e45db5515908e434420055138cc61a2aa88d2b91e25543e3c19482a8af428c0d9527da2a20094a2b5263805e47b27fbc4ff084125b62fc863292d325b44b44af18f0a498c93e496992d22bc2014ce491fee3c3c7c78591005154363c283b0aa174ae478755098f0a192a9becfc71fee1b1c7fd52558f0649528adc2530f0e158488c9274a243064c75846478f0a191c887c8d524f5130635084c092db25a4125824512d93966064842295ff05042574afd9b0644849664a8fa976161a41ac77f09a6474c41a4a7b951e0b8c53d4af79cb203fc6f94aef80a60a22551c77509b2456a477c8ef25992a4e06c80d715252a86322864321112a5e142937c9523092c1208910951f29ec16e8aa293cf14444f3496184a61582499c93312a525764b0895c951b0e3429e917091231dfc35084d311212a2e5118939065a242253ec93914460ca449a48f391e6439253dcaff05c22a421ebc05307ad29d61c6917092c725141be890e92bb2574494496194fa))))) (q (q (q (ReplayFast.packedGroup 6 0x309c5b48cd30cca16542cd812f180a0f248c18b9f194e0b1c86290c9117a2e9a602c5f30b2a166c423884b219222ac8938ba7173e02246af828100561e725d3c5f321820ae46804b698be616542cd94352782081c5f18d69005602248c181270cc6211c3ce90c911560a046af4b1b871a0ef2212c84110da114c30b80d92576036422988410f96041c05384249633154c978474f84b21d3a409d0fd0cd6204a589c0352afd2c461cc81690fd52c3e3bd81bb0a2a301233dc0d90cf52c36359834706412c262af931109e12c1e3cc83b8960b0e34abc4afb94da29244e782df06ee28441518a3c95d71d7c3b587571a5a44d2574c3370d5e1bba573c7830ac211549274adf825e55ea4facfab047927ce2ca858f0b3242224f8c58f1ead26a62c0857d0bd1269e87c909c93170e8c3cb86270ee1256e357831e92af475c32b4955860629c2440c02703be02d23c6c019002205823a5c34b14e5140657d8e1f03c6390a1fbc3c123d646da106c3f70a02061c65886450ed61d64226865d257230c44ff8761045208c43a582b50572341c1b883bd041a2ca23a5c3f7089a10a22b5c02b0785149e99683c28a0336541fb85950a022e9c65886430a4e212c89392b918620ad488d8c7e8a4f165495c8c3122a2495c5b4450187ee1134053842887ef356c2b581870b1e4ae461887e1005e0f24425912710a21f1c423874b1a820fdc5d3852718fe02442804527a5720ad461843f78ad6061c2c792b918621f8401783c9108e21443e3884b224e1d2c1fb4501a57230c42b587e1005e14040c38ab10b1e17d43ce88ab15be149c6948d9700a605423a5d0c9257230c42b587e1005e061c2c7949d083631fc5d38d951abe4fac88d82e119611d26044879c8ad715ac95c8c310b4209e401d84268ad74ae4618925716d20094a4e841b18fe2e9c6ca80890b2a15ac393d32f22a115ae07f8cb08a53450485d4501824e049428045278cca198c280ccd9292635ba268c50109f612b212dc25b0ad51166111913e850b1ab42644265911e220210ec699298d086e1d1862f0ee107460e884d10a6a153422c8549089a07448ab8ae9043a1a043a5821b0e921594ab792bf0ac609944d489f30f261e5c3c68957161e2c3458882e3065a0df414283b089a311340e8821d0a4e167c29487270442088c13089550ac6256c3aa87530a16134424d84cf08520fcc1f088f692ab14940e84727889a25540e84529889a07444aa844d03a208844c5854b089a074429484590a9a27c424d8525043a149c2cf844d03a20fb41f9805b0ac61d4c28588f70851149e22681d10a5211642a6854b13ea255411182610a4e470c4f84527a386134622681d10a4e455c22c821d0d021d2c2a6821b0e92152c5738b09134e0df42918563196a1e5c19684d116090a16142872693eb11340e8821d13ea19bc3388523294a1592294c529257d27d622681d112aa088438485870a462c4a293c78d0a4e158a4c5c52312b714243a9856292ab148c2b241d188b2151c2a68ac4839b07440e648f7806656323a7c38b25d51d360ba871184aa06b2323c8f70e51116622c8711089a14ac9a044d1850a1c9c4c544598e2211343a7845909a21e6c209844d0c8e143629a956e89a3113438885490a8e152c26844598e2215242a58547089a1164268c413162d11663a7854b0e221e5c2a4850d16321e6c5758285043a13442cf845889a31c442688757089a4d1c29a949f1af64e6a142c21d0d021d3410d87490c7a190c142474f8e2214342a4854b0a8e2c5c3c98b1a8a1b1c44226841289a31434268854b0a922b2a268c711043a19c43ab8755089a0f64268450d843a19c438887570ea6113420284430a1a201a268c4d108911c464aa8711043a11343a749558e220f6438894b90e222554438844d18ea112411984072ad6161a4aac21d089a167c1f64871889a1082388c8710e22151c2a58549162e11349b848bf84da00b409290f490e31c442a585470a9214ac58b47118a6a1c423a7c4a308211c4622685628c8f15242a58aeb065a26aa22cc4591b35125e0e9871106dd0eee19d825f0775115e35691a4850b0ec414286d088230f644fa421d889a256c20894a9043a10444ad844d0eaa148c9b482230ac9104e3ab87552ab10876208895b0a9a152c10e84130f2631a45834413889a1044a54895a843b1134208915712b621c445f874f0a9a087410d87490a96104c57385230a7255bc2b192bf0aca2c244d3879713e209941968b0506fa25541d682e31082191c3f1871f03ce05142594413882231a44ad4411882232bc4ad4411a246256c22b8545089a10441f78497092a31d42218449082613fc2798225047248a42594411a246256c22b844d07b61c2424a8c750b0e1044403822d26794cde1ec93370eca110a0e6c1cd00354d0e2a3854d0a9650bc58151238a9a151c2a58b03285e256a657c52b09552c7620594e68a1b08b421f850c93eb132c26482330eca11224adc5490a961134891934312b614e458e495b889a448c8ab854b0a924d0c5758871117e1d3c10d93810f2e2c6496089f506fa32bc287871f0aca191c13282e312b532be2a593430a92448c22693810f2e2c648ab8aeb0a6a1594132895b05c632ba9a1c44d2246532c1ec854d0a924d0c29c8b10a687153422688bf10e2448ca6583d90a92) (ReplayFast.packedGroup 6 0x1fc02d857b22be51644348019274600dc1f383e913b2309c3aa8795076a4c541a182bf0646042c7c14c27990a098c2bd83bd05720dfc61389a307c61ab435c8342984f309c08e825704c60e4415f4d53810225745c283350d75268e1ce857b22be006400986590dce4c544d18d53184e43642574d53984e04ea4d1c57b22be15fc2be83e3134613343b8849b0e252766939857d0af621a400c83e700b60ad415989d929b2358c8b1921704c6047407587550ea60f8c83a94fe93b30f9c1ce805b22be21a400c80130102428c0d491e30eaa1d5c4ec82b1039608f407b8c27887e108a4ecc2db277e453a45dc8690032004c1f383e90cb2016c040895d21460b5c925876507c61b9c266833f02822a02434c8690b1e27643228c2710d227643228d690b1e35f477985af0baa22ec427912b1c6e354c77f82c725dd35f6889886893b335a4434858f07ce35f44ec8f4c9afb163c1f3863f22263bbc2d785d5116a22ec86490ab109e2c2477c8d53225638c26bcc5c30d5a0f8a6b4cd6910d218fc2c78c27984e0f026b7c58f078135a602d8037003621a42c783e71ad23df483b85af1af2175c45a88bb2156213c6b780971f4e0b1c8664d798d8a4e8c83f4d6f8b1e44ac7344d6990d2163c3228d691efe35bca0b85da9adf1b149d18f849ad321a43228d5b8b1e16bca0c4d5380b600ccac54b09858e17cc8658007053d23de2f991a284030804a694869a572016c47b8037003629841f3805b006e006c58483e907ce21a46be8a009a530e3496a4b098146025c2114a61a3ba0a9416a49cba5fa038a434c86900b600dc00d83e707d2196449180c1084610a4204840d0a7a0fd4287853f0a6a29445308a6d139629940dd86f704861de42288b08941b460c015932e90d300dc9c4807f00b6006c1f383e90cb20f2c8cf86a5139639641fa80a3240228342148409081a294453080e30a1e14f44348a6d111e466247bc3e707d2196402d93ef1eaa2a441e0884b224e182c88d88f70be23bf403d8d291e8523de1f483e71e96016c30585f11e8623dc71a8103124534a6051801a9a43348409b8133026204d46948343068e2a041318c9b07c5350608181df016534e629e84b29a532a1c1f18c9b04c60cf435783229a4346349c4919e9a0f00ac1e4932d1a01127616b924b05aa21e43b29507093a4772680c02b19b3040c9f548798b0a21e2669c23305b532d61ef94b70b0d32c611282da893b0f7c0bc849c995f163c977449d899a12742c34ca78b1e16bc9674c9f993e12ca63fcf2b0d8a3cba63cc535085130c616180970575309e424884b2172449c607d2f90ba930160178125032a521259fc34b167e0a8220ac415100d038601780e111712fee0818be38056022405887bd0f8e4324428829f0ade0f225d3c85110890f1e01783c6973f44748864b698c4a541a59ac4d714452c860ba8a878d5a13321aac6f703760d52542c2470a26157a541c1730c212a0635c94b094e72c8447e49a7a7a24ed2458c25f2a8d21f6155870f06e521e6153909e902716bca1047f3832e4fda3f3c047279516c64d391de89f313e40ea453b858a357a277d58510b1003602484b7001a21f424444e78466089403e815d035910060b487e706150f3630790ad22fd0eee0dc837b03d10e4e3ca83ba86ab091c2899575262213ba140c011006600dc94d426ba2fa1a720dfc2c71abd012e6c3839f0742012c6c681bf2772334a0dfc1bf18f20a041358c27057234041a5859b073e0e8c6078a7284d70a04053826b18150a065cf802b037e31e42ca828103ae0afc2cd839f073a0e4438a881d194e22f416394528503166c9db87bd2192303c6af41bf837e00ac0188b9f056a309a0dfc1bf1a020e8c1cf93e51a72012c6c6859505020d545cf8393242a309a1c9c08b0be209d494387fb0f8a02d41bd84a70fe635a21aac1bf1a020e8c1cf93e51a7217c415a8c27279a329c6bc92490c86107c6a94281837e34041d1839f27ca34e45f182810507029c15a8c0a850316545cf808b03be22c20dfc3a3073e4f940258d8d056e06fc1aa8739084d06fe0258d8d07460e7c9f28d39056e06fc5f185f10b2a0a044098d69044e08bc251820a85030e8c1cf93e5037e2f8c09282b7173e0dd40258d8d0b36109c39c8355079a0a0c1408392879b0e8c1cf93e51a72022c015859524b50e4e287839f07420e8c1ce8a81150e2a0c29d86f9150a094c91d4355873e0e741c841bf9a72012c6c68bfb1af2129c6b484e510f1012e2ca839f0746012c63c93e51a7217c41aa8b9f0056460c045884710a2213486887d5119210049f881bf17c621d42f8859b166a0e4c5b18cd3278235a433181270912544c27383cd11561a240a686a1098a1c6c2d893e296c7047c332812511561e7414190d4837f166c59a8393286a334c33288ab0b6a16bc2d985b11a4235fc1f48b63008e003409781bf0d121a2c3ba87170e3e4b244594355856a4ae4613404b80962e9c6028d68809717cc2ca8b350b360e4c5f183552306012c5b48cd286ab2f8c2f98595166a166c1c9820719a643fc025c1250cca00bc4238851109a047c45587d50096232486a82ed0b6223740a686890d1606e41aa824128592e9e6188ba7173d30c66ce84a51af12e9e95c8c270b2a166c5d388bd1186329c864884f058e43141e44c05a572)) (q (ReplayFast.packedGroup 6 0x315c6158c19183e309421690bc8f0f05ac3c390d489eb19e427a84a0a7e743cc2fe821ca7df1c7c30651f58f2247d29f1c38502c14f6e2ca9152a7a30f0c215845aa6df4dbc211465d8ebe197254ac24715292bb62bf8aec816f0cac05b52998c324a6242fc59510bd275e1d289d6a5bb0e1c96e4b0f86fa2c3a575c76d15d54f3e382945aa79b025ca7e52a18f264a82996c1cb265925863c38960a77f166489549f18b3a27c29dcc7990f5522c619a88b097b7093ca86498b8a9e262a314c6a92aa51056314841483a307445ed4b5d83a22d726aec1d11ab935660e88d58999b07446664c1d83a230725ccc1d1173135860e88d609a6f074469b4d4f83a2353a6b2c1d11ac934660e88d189aab07446aa46698a9219a29cdc39928552a563bc8a9495db160c57640b789b202da9c2c3252a5d085e3bf8216a1e31acc8784aa384822a8a591c0f316454dfe9259470a6df10a429884168c0f165430352238f06488a93ac15b2699452693a9149059d4a1628988ea8a5b07242969284a6834dbc2af530d8f2e4e0297fc25925fd491e3c18617248e4c3299fc89707814cf628b926aa4f3149420b51f58bce47d222cc31d06361d5422c47818f0249e2997d2f10dda1abc19e532d85de0dca48fc925123e134c49051b38b7a46ca46dc66511b61a2298ac6970eba55546224f138b3a163c7894e4b805e392a8b9c7650eae1b9a355c6ab0b91392e8b983c88a03140472552fd962606ba6efc191032a377a929c78528f9066612592530331488e128845524454be61708dd891ff4a8c11688fea5e31e449e752ef8d5e0c822aec7790ab90cbe012832ea59309349ed4c8d8efe323291bc251246d47661bd91d896371e3c58d52bfa5723c0a95dc255041208ac0d752b791120f0a94dc2c3057a0dfc15852998f0a0b7c32652878f2a0ef292dc47319e912e61ca84b910823642927c6af0dd549260ca91c8a4771abc18e522da1562bba8f9c6ed1445473637693f490bf10b4895885f27e12ade9308688891b152c2a4848c93af275c55b51c38f2a0ee28dbc4af0e7212b28d1c59522a1467e8a083c8a2531654305912922a12bbe2da8aeea33302442fa9514a2ff14d4226956ea287179c1f85123862a0a6255ac25f066a05cc55a831ea1eb05ac86ac4d5240d43363ca8d16a1971e3c1c194d7235942b63ce87b100e1421695c8f48a0fb14f421050778a7a109a83ac175099540de1bd872a8a6f098429b4fab81a2109a7d3c6250885112e07a844a92af0cdc357831f0446450a2eec57b0b0617744ab4f83a13a4d427bec255038d275e1be89d6956f2adc4eb4f5784be1e6419a913e9eab491424548ef802600440fb81d490e70dec477445b90e6116a60ad46118293d0e50582dd148528161c291f2887b10f4a7a49b7839e26da21aca05086a28fa795c0a1082d0d8e2fe8363056110d643584349dfb285c51082df1401141e29585069cb324841708a0a9c6f13640b4832b26fd38d604994b29b2f285c48b82dd140136561708a009b1b25c41708906996332c41de4d8787be1ae4a744b299442285c1718916956b1d5489f496f96522ad44b74d7f85e619fa12bc7530cfd02e69818257047a047405c90a49afb0b4c15e4d6980b64732528c5ff09e6105a504c57d27e527669c28a508937126c1f383e913b2282253ac70714e9354e5408d21828243e2642d11b215a206a57dc0c105792bd6223945895d30a9c15d4add920e25d4171897e93fb0e4416146958eca1d5c377441581de1052347c68f0d2a161a4fcc38b2339276695c93ee917748b484248699e522a4488147458f2a2ba224ed2b91e51126e504849b07ce0fa49d186ed093a288a263c17909262a1a24ecaf5206e1b3482286c90c8641f20e2c255038a06ba24dc05b006e276404081a10352131c1d1849b056a492c24e85c723be16c48af809328b9127624d82b9056a016c01b89d90102131c9d1849d05ae15ec3ab91e31175126e02d803713b202040d481a7098e4e8c1f3849b054e0a94151801b10d2108c9a8805b006e006c0d081a707ce105c21484f324e615ec2bf8745045a453c0a190f905f11d1616d87450eca461ca8348698746171c168915f28d1126e02d803713b202040d081a7098e492c939857b0afe0f8c24d83352612427417c886905aa08b424981428937016c263924b24e615ec1f1915f0afa00dc4ec8081034206a49d183e709360b5c3ab88ba8937492c2d8842313d6006c24d841693d70e8c07680a10479276626383e715f627624b7c9fd12de27ac4fc816b09aa4ada55acadd267e2ad257dd2170572458c15a875724ed27664ec909d062a01fc26393a307ce0fa432c834725323114373875724ee4a941598afb1762282257dcafb13ae0df42584bb1a11a5412504c3e707d2196451049d9898e03a403f93a307d24d1416d82b30eca1d5c3739163068d131e26392729347124c257494b90b62ec2263d45910d200649d1803707ce0fa432c805b0af615fc8af89d90102257485181a703522e144a583bd05720dfc1c689a31aa6131c257494b8cb225741ce80190eaa288450483d912961332504c65912ba455c57a8c271412134c50f4a0994120b8448f4c27941e0b8449249d98af651644348019274600dc1f3805b00fe276419e8347074242943578d2115fe0c8a4ecc263073a) (ReplayFast.packedGroup 6 0x12b4255855904f6485454e909523664ae46128c0916862e4c01283f8953b181c11b8767064231645fc9095155e3134423887517251ebe89f899084f7143c25584ad0796181c11b876704f60c8484a87af116e2a74a6b94a906062bbc402884f078216546ba4a9d8a1e12b425586070ece08dc13d8321212a335418187f10782217691688468f5f143c25584ad219e211c3d783c10fe316546c547afa19e211c42c887b0c0e1d9c11b827b064242541e587af295233441e083c30ae2001424447af90ba1ebc1818aee8ab3181c11d8237045208c46798ceb0ab2331c3f88c51153a24046784a9d8c0e1fc46288ceb153a129c5928cff0b0a16641e0884710a2433c3e38cfd19de3534676949d165631cc5c78d01192933f63038a9d094e33fc2cc83c1108e42ac3b387590dd633ac3f88c5100a608c411d8237045233cc2a7855308e60fac0d98b53131250fca0082e119291fc63038559198e08dc3b3831f19d60f2c54e8231047608a467987ef0eb246cc1f78b5308e600941e1884710ea2e4c67884a70dd647422accceb07962a743038231047608dc1148cf30fde143c2a987670aa2455409a84ab19e24254a4c8673096e0c841a485bd242a161c6068aaf108e433c43a855907d62d4c02483d50aea12142728ced293a106c6398b8f222e33f22acc607046208ec11b822919e6153c2a9855107de33bc02c80350ab2006c58b840f0fe1457e8aa9095095533ae3038ceb07d22d4c1f28cef0b76457c020860719fa16549f48c94953b181c28785530aa2155462a8017153a33ac630c5bb07c52a763038231047608dc1148cf317a2211442887bb108e433c28784ad29261d9c18f802f0ed61d642a78c6107d646cc6778c510ab2353416d8c9519da52746398cfd0cb60b1c3218a9c98c3181c118823b046e08a4679936727ee2d4a480c4b729ae4f5c63048ad847608dc114823129651fbe2cf87ee82c300d40b04607a572181a19dc33b066e058400782988fdf143c2bf947c8ec348c44ff46078a1e181c259947d0afe45646158c430b320f0442688c90cc21d843f781870d8a22b23f7c7ef0a1e12cca3e857f22b2310c2cc83c1109a232433091d10d7a22b64568c3c8ec31fbc2878607096651f493681370aa615548ef876725e2160c3b0876f88e60fba3b0c1a7006a473c949834712020582303d26d0fde09ec3b787610eb246c40a894c7094e19c42cf86e31776161c34e91d1108a17ac38a8635109630f48938606a4db154c2aa87ef23be09ec287876f0ec21d6425584ad23620544a63859f0dc6474423990bd07de52740d391cf24da4a4aa63c7ef04f6531c0a8549583c20f1aa46c5530aa2155400a80171807523420b4b45819202023f7c7ef168a4ae40c38ab11806163c1e088492172175431f8c3c938f14444e35415a9260c8a414c02f292a053a3f7c767046e143c41484ad29260c8c3f786e30b3e1d841358a8d067d20a6a0a87ef094e1b8c5a292b917f230f46128c2b29d216541e088471096433c89394d7182653d459588291411535e25b88b6a82b1fbc2538b45282a4ae4570cbf9187a304c5bf8c251856460c25b8ae0a82b143c90dc3e50851401e2a785531295232e95c8c428fdf4ae490d88cb168a310c5fc8c3d1776164ca6b94e9200e53f4a0a87eea9eb143ca7a5007988630f438f94d70b26143c8038c1307ca10a4a3e85851655401ea7485b5200d486e0a2921aa8e3198c3329471184953f628785b5182653d61f28420a9d317c42f98c19293a2ff2a73c68b0aee4302a6bc6610cc62c946125471a9263022465c187168a535ca3892b9187a1c7c4658c2aa9af061ca3891031885532e8aa84ac968b2d14a63d2310b42143c2a9855104f2004c62a4b4593fe143c2a98551096631542d18b44a9734ae461554b399e62d940c88be6a6cf064c0ca8b528feb4d9c47e402d805a1fd2a58c079003552a666884b71995527e60c84e518494b260b592c8a8fb12cc59284aaa8e316342c88c42a8d31e2c32d545ba32e4d4aa29c011002a027c04081a92a554f16019931e94170b745054b3fa8b234c246bc6650b261c842f9868b11ae432408f8b3e81e703bc079936aa5d3049c24451998b321c7c3d383c4a18f466455746b18d6205e426550b78b3e1b8c59748cb8d8a0f044268849119242e485b486f93be145456946bf907e233c3bb861908aa55dc90f86bf0c99219e97483228f9b14d425947bf814e44f20f6c0d103d9041e128810684e7145413947b984c24d1a084c25101ae0b843c185470c3221bc43388190f9a232c8b682cf0212041c90f864d008e007c2f9858b0c1e22f446190c921561ee43e293b522c201c49db81b916211c669e290d1218d1afe30282e10c32094406b87830a8e0e6c4208839114a1f2c40a85610abe0424083916d059e1c6400f80890b5e22bc35f87bea85b428c0d6443780c610daa15c5e50bc2161aa10d303041546ee12a91bb04114cbe2f3932ea36309ec8d885bd02a15066079801aa4170dcc11e82d1241509ce0dd9241042a09ca91cc45504a248e281cc45320711ac62648d310d620beaa0bc6f70a2222bc44e855c96f7148c2b3822326d1176e1c782108bb316f49f945bf8bb615b42ec44eb80422dea260c5bf2aa10996260826509d54fd624c867302854d7e130935ea1ab190ca3050bd8aa2))) (q (q (ReplayFast.packedGroup 6 0x4b46128a9d0b1e47f2096c18702a204b49f040e187f201be118876700de1d6407087f0846301bc3b085530a9e13a4118823b046e08a45cb8cf28ec31d8427480e100de1fbc2d08821122a4564456491589d225ca410c06f01c213a43b387590dd6401a3f8c6eb14451fbe3b387590dd6061c3f08c37032226023b0c76700de1d6407086eb16ea319c5b244e980de08dc11481b281c309ec10684a300de12a42748b53167a2d840708b6489d309ec10684a90fde128c037823b046e08a411884e919e233cc5e89367290d13a613d820d09521fbc25184e917c235b42a287e7104232222a2c7bb174d13a613d820d09521fbc03784e9008e31dc5f388ad024e503a274c06f04f6083425484e917ce22b409387f1239113a6114823704f6083425481af0aa615540cb80e11782477c5eb84b7132901be2a281870b1e1d843f783c9264615142a9855500de2eb4274406f8ec21fbc11b8229035a15143f0885317b201bc5b24853830e2ac48cd46a7a3a20c8a30ec59923d115162d08279001e00ec009876104f608343b5823b156e0b6c4298375122a151430e873929f226b230ec545046e08a43b381ad095e50541a14545845208ec08c82370ece1af437181ad0a8a0e2c502833d13f60c8c33082fc8a8b08dc11481ad04761dac16d81190fde153c2a985450ece15442aa84af292612841918661067a0e34592893f127624f44a08935121e24a44a2890909aa0e6435382470c3a1de4a0b4b25964a2cac07f8ba328ce2ed40c9948a965747b45ba4b25a3da330a429cab70ec208dc3ac855304521d9c2a883bd035a0d1c19e86e310a60c8a55bc2290476168413c803b0232003c3b0876b0eb216f494782d905660a9c1de85870cc208dc11481ad068e1b8c4fdc6bd13f6330c9318bc693f7179c5944853a2aa12ba037c18700de27ea096c85302591b0e02c9450825b008ca184129968654cc426888b10a21eec4238875219e00940c19431165a198c13d854518ae26ac024919509120f4426e806d0d8604a409680d908a20944915855e953b09ec10684a9164d2a6eab2800f04f101be2c78ab100dd27ee0c38b4b1956011c2c795350f671ecc27549ad846e08a40d6827b041a08dc3b387390dc61a741a1858325212456593876b047608a492b82b3167a0ae44d682d917862de45e38119058e03fc48a49c7801e4d224d8c715294526b62d0876b04762f045e985bd056609e416c800f052d26ae61284b718ad181e366926e87f34ae4606427b87f209ec4ff81870c0e26ac8898c0c935709ec1fc89ad13fe061c4d894b88fcb1e8c14c43f98a1e12cc4e3827b030e054459389ab032a181c28785530aa222b43f28c2b18aa2adc897802f02420c0c423885121561f54577814f1a4a078c1f383f91a051f9613d87e4938f09ec59381870c0e143c2a985510b1e315409089c7220630324e3c27b030e181c89788510f8e00bc28789c705722e3c21381e1293a4edc63949c78c0e09ec0c3912f10a21f5401789fb19d126c63668a22935709ec0c39113135600bc13d87e1030e163c4d883c0935709ec0c3858f0792212485c89c713fe2a6c4d58a9d225a2ade28784ad2926335254ec27b13fe181c28785530aa2532c66349ab84f61f844d58186953709ec4ff850f02a212ca4e3c27b030e163c1e489b18c0e303442490b904f6061c4d8912d185526c63038c0d109242e413d81871562054462186c7233526b613d8607153526ae2c791e890df21bc4b5c517138d236e87f8847023e049433292c30b3243fca45884d065631723f7c02f004a2cf22accc25281a2eea1fcc50f057210a213dc607046e154c3b385550ab209ec1fc87ef23be0fa41c483210082236c4d584a7242a25ac4d88031155e211c08f8a9d16c22d3c4d68b46953b4f2ca5c49b18f76214455749ad86062b7a4d5c7ef0712143c255948d29e925ae6158c5718ee2d0a46dc50f0aa615448af47ef87f209ec2ac86070a1e08dc2a987670aa234943f7804111b645542559215212a304c1908031155e01644288b590f764f2a46dc27b1a4a0fe42ac8ccb2572304c90a8d350d9216643328ab68fdf09ec1fc850f0aa615443f78ccb22aa12ac90a92b918251fbe13d8d2507f2156430382370ece0b9418f92b918264854ab28d3518a61b242cc830311b50fe613d85590a1e154c2a88c550242005c1c48bd70fde34921c4c5530aaa318213dc3f90aa6143c2a8838918aa048413d94930ab225ac3f78bca92d70fe42a9850f0aa20e2462a80170242181c1148237035e1d9c13d9493063e156495c87ef177655945e08303131a065c92b8b3c8fdf06543d7c02f29090fe62a9850f0aa20e2462a812117ce20a40f081e31746340c15c94b8871309ec2538b250cc20e246c7859907822134464868b0e3e362a1c4c3890a1e0fe41f5842087f309ec5928661094e15641fc8b751b4e065c012941f07890fe63648599156d0e2613d9493094e2c942c28b2b0ece181c3ac86eb046e0c7c2ac850f045210a41f581b30c0e1d6411487ae84f7143c25684ab242a52e495c87ef0a1e12b4255855904f6181c90a8a9d0b7a08dc3b383f9063e19cc2c39499026a154c2aa8c25096e0e2402c83eb006a006c20790bc8713181c11b854f0aa608a42a881b31686065c4d689ab0a22144ca4f89b112d652741c443f98a1e) (ReplayFast.packedGroup 6 0x3b1a5ebcded224240a239ec7890e792f4e14c9303214a08ea5e8c0172a992f2e391851e978f064ca9a8e4b10a200243dd84ea97871e648f14bc1808e4fa25ddc255217d0bd617a8586976b1e3c6584ba7806216b45cb4ba3858e32ba5ceccb523bd2e5e2c792ce971f06a40d08092971b06a40d0823a96ff163c96b411d84c604725bcc13500352dd638f87251fb9191e0dd86f70c8d2d963848b249017428c4054985944653944c24b61814208ea5acc227047204725a9c7090a092d3e3aa87650cb52d2e0ea823a968f21e42c34b438e4a1c8c83f4361857a0d84161448b8aee17ac24584e3082d2cf631985d6966b222c26d4b338ed21d6c3754b31843a066a596c0a1013a19d2595d11f082d2c9e2eb82fa964b17ec20b4b1d8e4a18321e6c5f30799070638481c095c344749409154956f0e7c1c84ab18276006a54ec1cf0396006a527c19124f9281600f910a93ff05dc0a149fb874205cc11d49f5a84a446488449eb977252f24d6d1bd084526ae2478b1c855f0abc0e792d0933b0b4411d499586b644724c0c06100ba08ea49dc1410cfa44da2c6c58d21511c1e01a87ee87071c1c1c1873e81eb03d47bd491589b21dfc36a90ef1c6d23ee04f823a91bb08ec98187ee919711e492f48ad8d5a1bba43fc6b902fe518c6a9801b2712073c11d485f94264eac511406f80de482a21bc06f086d214e037931e904301bc9e245d980de1762260c06f09811fc603794528fdf01bc9e347e180de27aa3ebc06f1c691dc60378f7c838b01bc0e240b980de02e23b5c06f13e9086e037821a8ecf01bc650475980de50a2049c06f01251c7603795668de301bcab1467780de55c233ac06f220119a60378d2c8cbf01bc37845d780de19da0e3c06f038d04ee037813a8bab01bc914455980de4c822aac06f11f5154e03791328aa301bc8ae454f80de43ca29dc06f21b914ce03790e0871301bc32f427b80de436211ec06f0ee108ee037823c84530e3c0e485332625083612a8cf7035d070603795672695066eaaf86ea830f01bc0f793c682a301bc2fc93f2825b160c33a9293064501be13d820d00de066c0e0812d014e00ac38e83e9257205440c38bbb1826129442f83c518322b84423949d0f9e432429d8bfc82a34ae403781c1025a054438e418780de070409692570e39054692b8c3c825b0e2495c81c1025a16542cc8bf5187a48546d3412d825a061c0e087e1078221344648151164e09ec1068c2b0952310c33193c2825b01bc1f4812d006607040cd876b045246cc3e783010476304c60c8bbb02a20f042168847023e434456f93dd18122ff409a80972a9908ee03787cf0ed608ec15a82d8845301bc1f485510a9e08a4609455184522fe22a7c12d0452066c60c83c1228235321c4c1c100de2de495c8b7f24ae27fa11bc2410e36422a0e0c84500de070411b86bd0a9e495c1c4454f909242e40c38ab10b1e17540cd81870c7a191465e4237909242e4429819b0a9e155411b8a6714a61144227892514d6032443f438990a21f5495c802f028a09ec1068c43094615640c19007185508de0e088510faa4ae4017827b041a08a462184a30dc6309461588b9181908a692b806e838301bc0e09257257251c493186bd0d02153c2a9931b185630944a59493030608a20e0c849217208dc0e085990336061ca119107197908de2cc819b00de529c02d83890b4e061c2ea85d70c8a1b1465541c196621a0442688c910a2211c08f802f1a4a4c6c68f94931996199430e8669133a498a0cdc1c100de355c1f58187033635b411b931b22264e8c615423784f6083438e841f1745066e03781c11aae0fac0c38b3300d209ec106854f0aa6154423f84a3094a524c6c78be719aa00bc89782370cca211c428884d24c6047c3ea88c90d8e19a496188dd26f205a41208b170fae066a11bc27b041a128ca498d8f0c3a33520e0c06f03820fac3f79479096e3544a3c827b041a128c25294931ace333c5ee86650c3a135c93141c184f608340e0841f0fde0f2c1f641c18fde51e425b827b041a0704593871d094a2e720e0c7ef28f212dc3ac8767030e44bc42688c90fe2070462186c5046d07060e0912e8ecf061c13d820d0946444c6124759830e1fbca3c84b700de1f8489788510faa4e8c3f0802f030e1d643b386e7275a35dca498ce5024a2cd40a647f184f608345ce84a329262ed49e98b8c8fdf1fbc0c3806f22261fc4a5383e70af649cc60f47f1830e444c609818700de1d643b393a30dce4eb469a47ef80de0fa468d83eb00dd1f3e02c928e87f3115452740e193261354560406fa57201bc13d820d07f22eec254806f168630ac0708c4328e21b24a8b43f980de2d0c615827b041a05143e784a329260fe462147cf80de2d0c0708c2b032e00840a28c250ab2049c8fe8c770f9e15c44d58bee846f51c493142298c3a3022096c27b083a0832070c0e100de52e2070c0e100de4ae45a141298cd60bb2070c0e1025a04a4037827b041a08dc2a785530452288c5cb81ad0952232a3b0c4d3143504a6070812d1446154c2a78b97046e08a40d692b904f60834252814500de04a40a844e987de16ec2f443f998122eec0c9861c846315fc2f4415184f6083461284a5177504b635e812d0dc64ae40378c4328e2545a096c06f0eb21d9c3738a9d032609ec10684a3030e)) (q (ReplayFast.packedGroup 6 0x50424c832323ae23b419f442d824219642f185df0bce54e431a867504d6107495c887d117e10b47a648bf8b2a3bdc68f442d9e8a3cf42168efe90fb3bcc4d98e768ec3288c3b08a1e8d1f3c1c7848eed1e1610b477a4675896612bc20e84990d1d067614087f10502110c33a81a3033a21f405e8c31156e024a43ec07926d519d632c80f50f9e2d3c14092950bce178c237818310be19d46cb88be8ceb084c59784ae8887196407a87cf050201e403e83e90bce2d3c23782bd058619d40d481a108860cfc1ce88ed06fe133c4dc444387420c8c267835b1372340c9f2844301ed19d614086750fe31e6491346758502196403c867502b60af471a82a926d519d632c8281057a01e403e85e30bbe19d4a36880a8ceb0af471a8f811e0a21f415485872146006c24c8142899f026c3f8413b8136027c33a40f58cb22d3c140807900fa178c2ef85e70c4e4ee499c84cf01ea21e42c3813b067d261615b842282770bcc66840f5850219645a793b9099e06a40d3862700f201f499c816f00320fa407a81830bc6177c8d9898501a20c0418793b92a7229449dc83a30cb218d415382a305a20adc2c3875902762e243308f2b15d212c47408f311e6e54c473e4e8180622abc42388751d8a5184826905d1d023b2a762d049209e3b14740c4b725d12ba695c8e8110023c72528cbef057526161d182bd05460b445e98e34899f189c03c807d267205bc2f185df038a133c8d990e902aa3392267c0191f4a43c4177858707222ba2140c6590bce42a41a18a5111da18843cc865922ae42a484587cf07d2179c5a7846f160e44fc1bf82230502133c0408015056243744a5849d130a4ae477850dd9296542a528d30d0cb20fa485485e7068a264424e846f14a200cc5a790d981020054a5e894a94a342a415e8a510f2e4c64875865b0c42108c051927894a319642f38345132212744a5865907d22d3c23784cf099208ac1118233046a214c7bd80110846294421450a98cb2422c3e785e3169e11bc1d090a90f3223b431091d7163e436415d82bd076600cc4108081045a061c5769426a1b318841d0846f217e4bac1618221279a0bc49f650bf86fe0ecc1408d8f10a542a632c908b0bce0d1c85450bda7ca108a854c65907421f3c2f185df169e11bc18e83210456088c4108853057a3c1414089ad8b0a26b2845c65907d211bc31393b901ea2c64040803305860af415182a700224dbc1c850719ff23e3c88b8e48a0cb108c20b902f8a5610a245fcfaf1d3222fc7815007a84e340a7d2d0a5063d3e06161836107213df615e8f0505612db65b687e89e0b0af41ad82c29c6b495c4fe4e1da5723c925f7d32d07212a661c3911d236d275e38e84cc86e30acc57c42f585ea0dc2465c94b297a13341f0945c88f304f411d446f819211e44eb83e908de232c54c9257114f2fbc15e41cf8032073c4534da789360fb2661c69b23ad0bd615582f506dd05f60be84cc8d1f475c66145dd8f16177432b86210d1e45ca6c7c09f0561362e256813b18a913d627a84b288f311e4a8049d788f21962258c9d7096135de98892849aeb179c32c45c98b9208f254ac37b152932263118c889adb1e2c3a045c18c4e17026b3c5e30b0d2cae59585869aaf4ae4782424d849a20d26a9c35f0ecd35462f3944e9a6b1c1411e4d2d8ebe1d02692d411223523be3ae88ee90ff0e8443f4d218b2a347e89c860a967f2cfc5404d1b845602948524d038742429400d823b027a0c8a67fc779247933f64be8a43064e28ba520ca41148532f652e898309aa29a22e9c58f0ba60f0235ac02f1c3905e60bc8cbc87bf161c35a83de99ef28ac1948a3e99e70e7c11d406380c605d41f14cf184f604ec257445d88ba44aa56fc031194d073605081cd082d116e22d83c4936b472c56f486187c2006a2fac4d9136910b62fa842c812302449ff442d812210b44308d4c99df41bc765861d201933b65118a17143e48244b944f589ea12ba35dc5b90d75320e7ee8c831d3533ae0178e7899d330f49564ce5846608940d74cd58466438c16d4cd1a6c643a2667c5252935332e61e8322998f09647d24cc38c02161a65ec493099529064ba84d514811c3e387870b285532d63349134995f167c378869c99571bc438e84ae8383070411e46eb8eca1d5c3754ca1981604ea64acd2122192f462dd956a8a770e7c11e853b17a123be3008bb889f71d7464a436586ca13ec47749e78a2e279a64ac60118793226310821d29bd31de204880698e7089c11c81188cbb1d4c32e4b9fa3be2e7c87c46e98dd2288a02ec05d05312c6600a8b1898bb1e2433b4c598a2e0ffa0b8c17100cd315e168832298a74ae47184c51862a08f2358c2130d612f4638585869633003c5e845c996321ad42c343df87be1722260c3a30982453a45dd045117531363c493ce988713cca4d4c3d8d6e1acc2c34c37895210a23edcf810fb641c23b5c1f10ed530ae317862b043a45ca612c5fb0479307e34d85869833107c2594bdd8db61b8411e4ad982864772374c99b159e1ba456c4bd997ba065c5ec4c13813603da5fecbfd182641b4364906098271b1c3669064981b0edc1dc822525cd3026023810529f52ff6817902b0d8a40a25fcd32b26012fd6211842917df14aca4d4be79cba040c07f8e0497c317148914bdd9b6e06547044bd98322) (q (ReplayFast.packedGroup 6 0x4a844bd4c45988a42a43764c4599fa252c7e34c259e063efc7b18a6b155d2ba62f0821c94db3bdc63c83f892f733f495f4267857a17fc94d42638f1e34d205cc49b26ee2572014c4230172099c014879504c60474072839d12f528ae1bf93e492f753646b18c9b00ee25ec37186dd0bc21e4c57484170aa214ac27e84aa92f70fb46bc90650f2717dc6124267817200a443e83370846413c13384579dba101c94d4029817200a422b839d29b2358c1318c9b023a039477b8a2b1b4d115e014849b01723bdc43e845724ae26a43c9879ba6ee4a6a24fc38b25fd115e6d3802884cf02e42118f830ad245bc3cd8267199e115c15e402981720e7477b802907d226a424f8d6329b2098c08e8c9b01ca41924b7c52b26c9127e77b80b9068634c411884231e621e4c24f840510ff315464f853d24251e4e43e8ef71455170e075811c8ab3245c51084f988aa287a24fcf31073a00d40b0808104b201542ac84490eae479a22bcf3110fa0e7401b88531a2e0dfc27c42efa4e615f48324029868602e401483ed018f455c21183d9087e252c08e904f2a1500a68ab8ef707f2485c131811d01ca0fb403d807729b203e4211945910fe368c2bd85c3270e49cc00d82ef27ca00a205cc347067a1abc2118ef701720fa42f280c729b201dc03d849e818f02e41f4833d1a620d1c37192570d7a108c77b887d018e1e4c9bb840728563cc443e90e11d0102e66d380b8818f126c43e895d26ee1e4a05cc3471afe108c2038d7d1afe33841a391731a4e0f6c19e86af0dce1dcc6228a6f29b201ec03b8423064a102400d83a11ac6326c11f8457018e1ffc18086bd1dee01a457f832328b24dfc14e897b028a436405c850f06e24a94258908d12dd25ee4658371254a25ec53684b1190535fe77b834719c21ffc84b4ce188460d1c19e8ef710fa1e4c2038ce11afb0fb41ed821c99c3413c35e91732ab60fb4798805b010200d4740479387f21e4c2b185250b492cf63e7908a893f35fc207c07b00ee53642f086e30dca495c357849f081e028ca158b3d0f9e35f493b419d867a0fa469883470dc61b9443e8f3112ba4ddc2d2840b285633840ce4d7f9a4e4ddc69e8c750f9e006c1798322967b0e849a28b3d0645343607480190d7a343224fc5e10bca1abc00d85a516ca102ca15849f1afd438601a9049214a04b42554e8181d2343672c8c2699c334340b045a5964a338433b40e9805e00ac70f40b9867a0d1ca6c807b07da1abc2118a6f22e6169405c8323263a337a05cc05b068e0cf435783a10b8e4534a2c80e905b202e48de8e810cfd436674084aaa153101c10e47879436287c4b98787142d425e50f8a19089e288267ec973142e0cb45114a4585460e424bbca4512ee113c67e4e81826e058257fc13515fd36565108d95122d26fe3ca86af1d0102de05b89bea1173df4191505d9e0a0bf2827c037245e310a480c9011e192f762fe85f917b941367829496a0933cc429f81609fab4f545ee4f839dee0fe24acc98312b1309e8bb8c2698ff4ae463f497f8eca28ea05bc3f9016e25fa76ecf8326ed39b673681df1db93ed6855828a9e8b0a9c7a24fb184760b449774f5180623d424d6c5810afa26b277fc49b21b13966a5f8c9e9c5b3f347208fc71f963efc0158595079216b442390cf07aa11c425a894a9b1b0fa46934c439802020235ac02b0d69309e95c83c91e2e4fe478048cba5723bfc465402da0023a9c78a802d1ed929be3ae87530dcd28c6a4d842692ff28c4532937912fd29b67ea8e491f6a3fec75081df1a0529ae8a08da094b3108c62184288463160c1184a2b935241924bbc97714560c9c51f4a3b90fa3cc4aa6895c945b481c9338a2c93b3050417f82a98552006a465d2b91c5a547478b4029919600a24bdc97b1fb1260e9c2937d1f961b147e740b79b1a396405b891905c2280a4bdce4d1d4a077c7db90031a063a924b2c9cd14ce29bc57e8a3a86ab13644b2897b06aa260a4dfcc2714d50fe684b83f913b125964e189bf29422592470ca5914da2994470897e87f3425c81c83f89f4b31d42244f81a32e0b6a7a8c02b1c593c469b69338917f4ae47168e791e22078445f468fa5721a3a7a2c28f0b0d3cf661e92b49907320c7d84f31802646d278ed4590b8e4dfa77fcf170cca3c0277bc47301e93bce2f88d209de321d45db4891a5723d422acc89103e21562762d39525693a0619b8b1e9cef088c1044e3589aa4b226c3c17329e11afe17186be9a3f113c9234d03805e45d2096c67d025933462cb881c8213115408448798afa21e2290c02b0a412bb62c28aec96db00f45b649ab848e459a386c70d13550abe07682ae87071e3c1c14c8588a649920b6c54b02d912e628a84b887ef16641fb4727804a1c9a5c4c5f3225110061cc84008eb30e8c3ac4ae988de45aa46ac2e311a92ade2ca8c8494a3361c69849b384aa553a45fd2b910520494780402d8b5e00b20fac1fd03ea2082448c1610266156243ec011243903de9c980f68ceb11444484097812e0adc9f682f58036072e0e582f481eb196407a85e3088751a4a6d91d681eb196492b80f4885b17cc6904281a1b645520ced0650b0a327a07ac65907d20a0403e807901ea1f3c22180a7033a069c0d481a11816024c00d8b4f030619642f185e70cea12bc504869d27ea072c9f6842c8ceb) (ReplayFast.packedGroup 6 0x2594145c97326f2284a10dc19d274603e401483eb009a3bdc56e8cfd2a9621a426c8471143d067607c802907d6013424d8ef700d2060410d91b9033a365210dc3bf043612bc23f844d0515086e1df84af08fe1134698848f160a27e422f821a849b00ac6a3421b9446086ca3588bb0c7e287c1aa8890843731fc4344181809a3bdc59440f99e6210fc014824d07d63bdc026849b2746115c3a293d510fa03e40c086970d221b8436d82bd05862f741d9837f043a4a6c10d8c2b0e261aac268899c88af257419e8c2b1faa115c10e85fd0579115e14786aa81f31b8436d802927aa21f4026849b08be03e221fc029049a0fac8b993d51e6210fc3ca955d1956327a21fc24d096600a41f58a6f22e6013477b895d14760cf401b8c5d0a7e101e15e8a4505850936014804d06860d1c203849b1a624aac3408325089a0932207c38d058509365118a1f143609344b944078052013424d83431a620d1c1f58f31089a3bdc257847f2556327c2bf927305171ba44a592b928990136014804d08ea21f2142c343067a0e743ca83bd0e0e1dac14284a72ab907ce3978705164a109a08ec4750051039641d82fd06ce0afa026c02908ea0132028c13d027233cc17c404d9e6201341ce8051006a473c0b0808104b2015c02a85d5038e07c40f9919d077a1d543ca83430646525c063d11d09550146026802907d6014406393a301ca1e54a8592ab023a22b4133ca1f143613544b9411d8052013406393a307d60144798909301ca1a5c3488795073a1b6c15e82c306fe22fc5ee90bf0a560874389821a81f30a149bd84a3084e1e4c20b40e58686542c95f8a230d9a5442063c02900a20f9c1f58f31095e084c072803724e602042bf8057193e01d406340e5818e1af446540c7868602e64c18a2280a301449d1950b0052013495583eb07ce34c43a2894a81630e741d9837f1695014601483e71a6201341f5874525563cc464f857f24e64372026c02907ce0fac798844d009a014401a91cf0102117c824842701620cf434a86ed0ffe1aac34c8691237a0af2058c42700aa015c02083010d5e4bbca1380b10dc2129ca4b938b0b4902c621383f500ea05840eb917314de12ac355867d09424474271840b038e161c0fd8589162a0a7405880b90af20f04423884d21562264072828b018e16d47f040e59eda3da4392851e818f16bc14540b19fb63f647218fd11eca02c48c185ad0af23ed442340b981723f847b58a6b078102e61e08847109a433c44c90bb1fca2f2c7ef40b19fba3f647218fd10a524efa028c04d00520f9c1f58f3100a21bb43ff847108be02e4849950b057a0b0c1ba80b1050a123c2518a3081731bb469882c3209a0dd4a8580b1889a02c420c88be8163109c2878a4100f749ac50f405180520f9c19e84711a620c94014844d00d21e1a026c02907ce0fac2268069068e33f46498c8f1c823efc7e68e2d230600ac0038041009a014442880810f8e00d474c80b50162090c0ec87ec805300a403d811d01ca485c21180b9018d00a677b842300f600a443e80c724ae099c24d80f9080e41942be85850bfe427a203d1b320ca102c4d487950b49067601b92010566303207cc4070f3503ae2f59064818f369c014c0c700f604740729217084600a405cd25704cd00a6063807b023a039490b80f90052108c7f78ff10b2a39147f6826727463fcc36280ea80f701ec01b922f087d01ee2118c83081e067467e85e100f610a41928423114e08744bb407b885201ec2118ef70172229a207c19d00f600a424d8cfd0d7a4ae47a58e311e72163c9cf802b27f906760148e1d068e0674a6c8423067a0e8421f86dd0dca1e4c03d8ef7081e126c9bb84091679067621f8ef700f60674211443f9b4e01ee21f832500f600dc6228cfc887f031c07c80291c8a3f0c1a386bd00f600dc9178fef1fe2163c075d3a31fe600ac1e48851109a212c3e388c9224e4fac7c682b31fa6430439085770d09031e827807baa5200a60759257018e126c014842300f6170c9bb887d04cd0bbe2f08b3081d7369c063c02900f6170c82780c707d24ddc43e82670845031e03d802908460fb421f811d10fa413c063874508ad031e1f68029018e01ee03d8029023a0394211921705de099a03dc02922ae3e0a014c97b29b201ec075846d0052108c77b927f1312126c9bb8d2707da1d5c2fb862d24ae29b42f28b3094db33f44c3849c931325ec03d8029084626244bb840715d235f24c4c97b00f603aca6c927f08da00a477b8cfd1f8e3f344c4863d1f96495c95f49778dda1bac6c6407b884601ec24d83ed24ae229c21447ff806e311203dc97b29b22d6407c802908463bdc03d8c250ffe3114536842912ee178463c86df0db21e4c10e4c79884600a44bd8c2500f6311463c8c838bfe0af263cc97b29b2309477b842300521ffc03d8c4501f229b4214897707d201d463c9065263a00640b04c799a1a41924bbc3ed0dda128c2d8897694db3f345368f512765311691792730b461bb2536ce41005629b24bbd2ef12ed30964bd8029084633f4720802b1f9a0f1442887c71c8200ac07c8a6d81624fac0418f870bfe41924bdc029209e3bdc53680b912f60fa49bb87cf0856309467e85e11e62108c20384292092087435e86eb2ab63a024bdcef714da02e4827802908460fb41ed83d9188a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d687c805b8c62541a02bc1bb09d901561ed8d7a809b08ac73b402d83fe07dc11d4029805a013401480a7006648bc605404d8052013402a8111021609ec02d4055809a00a401980f90101013601480c9009a00a401683eb01ea00cc040805900ae015436f86e300ea0ee415b92011b2901d601683eb0239015e014803301020164016804d07d60fa402a85e124ae1b6436f821d02a21e4c3474055805200cc798802d009a167c03b83eb01ea0fa44d4823113d6015434e853901a209a443f870515190156016802907d603d411880331e62167c429869d0a7a21fc7fb84ac809b00a4019804d0222020405b8029005a00cc917802900660134088808100b23cc401683e900aa17842f283eb01ea01a41118075044a12cc25784f50a1e07f423f92a1193e3964295841d0a7a09a42c286a9088a1e544df8b31047a0c941d9863305760db414e83f904ce10fc4708783145a0d52026c029019200a4026803310a6061c01683e900aa00a4019808100ae01d402c88531e6201342f085e50d7a01dc1f580f5096612bc0fa84f7094245540ea841d0b0a1aa4222922f017605844ae86330f2a07020b0c02900660a8c90040bb984e024695c8cea80ab00a401980910222020402a80b783f2271a02ac029006602440888f31044a00b41f580f5046201dc1f4806900aa12cc20e8445193e1f3469894bd0eca553405b4091805201dc019804d012209ec0c385d4812300a4026802d07d603d4118807707d200cc02a8cf1096612bc02d81f510a613dc64f81d5297a1d543b29333147501de05d887c80ab00a401980550222020407c802900660444798887d044a00b41f580f5046226a41f484b3083a111429a8c9f13d616841fc952880ab00a4019804d19e2016c4298187005200cc016804d19e2016c429887d07d603d411889a907d212cc25784f7094227ac2d0805480b701dc3524055993e34c41a18117257d0136116810b104100b601680c9005100b60148033010201340b087951a2e271c014803301020584026879500b6015c03a8f31005a462c89f822107da107c20d850b18a900b601480330102016c1f6841f08ae00a4019808102c2013402d83ed0836107c77b81ef073a015c03a80551e6221f40c086bd18aa1a6434884e325023e040488d95005902465ee82b0805b2a4401683c12572211c7848ef521a202420c0c1c7005105860148033010201340b0818103a603e607c89c683a701340b08695005200cc77b8a3b01a2020402d805703021bb403a80551e620fb4238841f04d208ec9d186ed18aa1a5c0e984b10722355a0b0c0290066020406889c70052058420d841f01a211c402681ef050a115e9d184b2850b09a401480330102016c02b807500aa3cc443e80a7181608ec19e86af06462b84142428b9e0e3bb44808f00850b0a1415d8367292e07545378504850b0d7441d8629072107be014803300b22d120cec76509f5013601480c9009904e62bd91f6822f288c509832b12e5013608b804d02c211341a183bf00d2067208bc029006601341a18cfd022e047477b847114761d9477f828a823b03d4594411799fa00a40198081009a0d0c7e581171f7a047409c89c7083e106c74c8fc91f9a3f04017940482733f1c0148033010201647b1805b1f7e32440eb80f91d3200bc897884710a2433c3ea94d71f8a084c4608fae823b33f40268343005200cc0408059022e3ef47e5858f1ec6016c7df8fc301a2271c74c90fd108e212c86791271a9a3f0420e8fc91f9a18f458e404d8052032408e849b005200cc040804d050a03444e38139083e106c69881ef15c212b20f7c029006602044e38f31284e1d541de822103dd0a1608e80290066020402a8059056e0b5477b8d948273369c08e404d868e013208ec02901920e84014803310fa3cc404090a500b2047409c831b256a1d543b283b906fe1d9a09cc0290066020406889c702724e8c0e3cc1902c300a40198c42827300a401980811e62047409c80d1138e0aec0b08221038e107c20d81ef80b634c462a84ad0a162b843ae9426838f047409c916f1dee1564a944161805200cc0408f3110fa0e8441083bd0eaa1d5ca13954d06ce0bf42c28d8e8273047401480330102015402d887d214a3cc415b838b057202c42718c01083611c4698894b1f1e3c3c8638fe6823b00a4019808100b2016c43e90a51e620c041a38cfd161a0c6c95a8fcb1ec63efc17e875d0b1e045c08e89c71d32217487e411d80522c5415a92be822f0ae495f410f827211e207cc03303de07e4429404d805200cc040805900ae21f41908ec512fd00a601483eb038e00a408e80f9009a126c3ca874502c2043c08b8077050a4dd20b0c11d01f23cc468b8160838f00a423a811d01f200d443e8f31239e02040b0805700aa09644fc8d170716071c1a18755200e2db416141818ed21d6c377411d823a060221fcad315b6277c55981bb266a49021aac99f12ce2bf44c7419d833a288a145c79f24e621a210dc38b042103e6014847501f106761458a1e81f303e401483eb009a3bdc0ce918b0d2a06043a28795227e154c11282db1b29067607c802907d6013477b819d2746086c1df835512962c144fc82c3144a0dfc4488a1f144226f450a863f15290d561df93a30052013424d844d00d234c458289f905860af41bf829d143e) (ReplayFast.packedGroup 6 0x1e403e81a9140e0bd47d34b1f82e648bc007928f162b0a141914b0d8cb2178c2ef8b4f067e196c3d5862123ae531409681c70fd92a8e997834684f711cc3cc839d095e12cc3a788ed0cb2354487586210c46178c2c394c50922125424c8b031786097c1bf827b07de01e403e81a1003653dc5514b03868600a41f791df02f51976a9f865c92a325444764aa39526108c83283b31e564e4c11d427b84f60f8a4f7c5e71545279e4f389ee95474e54978461b8c362a8a57bcdcd1bb6378c46b8dd695272fd415f4a818032124c0be46b19a621ac24f6ca9307c527ae4f58b268983130416d417b8eca2a04191817b16d127964f689e909a6279257ac1a70051237646e8c67257d2b762a3854b0a9a2c0a56cc07928592b4e37191fa839700640e582b088f711ec98c4a53a95e294a547d0f92981280e16e8a0293ff3c444ff8f449273243c4a089391d4625124ffc49913fd1bbe4e38b6886f3237495f8c672a1504ee09d936a85df557c17786ee845f28545128379142d061e11781868fff1724547421b81a2086a2a0c5410ffd2ab63a98aac84c70e741314ab9937e540a037c39f00dd2ace2a494169563166468348ef8eca23ba323c5150c8d061e110818682db0e640b64aad8ebe354a45dc32511752aa60128b969527117c54943df89220f7a54ac43707dd2a4e4ef815f87ba03ba0abc15f02ae006a2a9c553063d2a4695c8e2e8d8f1b1c2c64a7b8b061acca6e4a6da32e0b62535c07d296117263aa85c894a70fb46b483f294974744118909e89d313a41f9472d84a21cb2523c3e71a6129161f883f308ce0f8a521c95d13052906694834289a352ac2684a3b85a64a3a4e6c9c9139a134c4e2480798ea201a139c47f04e528c68598e4c91c3238419f4a2d8026283e89b8583261d281e2678c13156103be077844893d70e7c17b49df803603bc63b49d79d4a400c30e8fb693a7089487249bf80fe00a24cec6a315511286255897f094124ce53d8932931f2ee49ab421b8a7e086a4c4c941128a243c54a89368c6719dc3194981886e318217ad3e501460bd24bfd2e5096525ee007922e80cf019c00d497793be243c22a89e092e307840f28ec892cb477416a4963a57237023bfc77f0da5246e8a782da920b12cc255813723192406067801a91f7001c393450b82be142a470cc3d0fd9237695c8f1691970b54116823315b108261168225041123062e383f0917f30ac456d1dd05b1229e9c492b091233d949c78dda90ff425410984ac90d32e7484e48678a7e49d242ec67d0955208630c88b281df03bca0c47ff82b6176a140c28122390a461089091211e057c9c3829111b91fb6433833e8f37186430b8a068f2f02243934791a5723cca3c3d0a506451dae0ef8e70898b538c26246a7987a1a9a3a2cb2121f20cfa383c02b1c6117263ae87650ed21722028c05105f51ba68d9909d07d91b865118993065a2ae2367ca15137a0ddc50b46ab8d56285a05ec0bd23751aae8ad8a1e8d2b33dc529468f81fe3eea346c77f23a61a1e3bf86ce8d0b00bc0128db68cef2f9c08181051b5918ce7218fd30202376a033d0a300cd18b695c8bfe8c53507430640bd819602f485191ae8137026c47d4611826a1d9a304d1051cb518068eb865a8bab3f747ed871f1fad17166e582c71ba9170e4b1891a80c7018c91a45b58056517a2d2c5f328bd154e1198d1a8a0b034498e44d184a2091c48244798d26307a221c91b112624821b9d23b275d0dbe2a9890680c74c34031415197a2161c5dc89d680c705440d8815502ba018c1b78373087f189c7884373a8b21dba1b7c063213a1dba031c5e700c605443f8836f087d018e03181510fe20dbe23c885e80c7178c03184730885018e23985df0bc605440d8923108ae43a43f8917b08de2d3c1f78e1d06de188431291d7151e247ca70806286df2d3ca9c87f10cb60dbc3b0406380c614147a1436fa52a134422b917b1776104c8c382130b6a0dbc2d283728b6b12c41c890271ee637b47de8c092059169615b8a588af3287c51289bd15fa28520a8c5e702a1154e4ba82dd12e105462398151087e33f43cc8b4f2772071c67e8b1f022d10fe2f1863508e637dc7e3843f205240d4820802525720f14794885122b2147c3e38ebb1a82396a21fd2b91e520acc21f4539948e0b74507452981320ab4300403f819e00fa28fc03b245d142e0ab93388973165430483c880c706c40ad80630a0a06cc11f8a4314ae27245348a930972297a282c45114a613ee2698a4a887f37dc8208b891f3d099e00b826683fb2ab40fe843e89ef1e5c23d921089eb4ae479044f384be515a276c1751a6255ac14c44df88be108a268c227046a06ca264cc6107dd11e694a846d88e62d3a22bc225247d111695c8dbc887f3f1c6ef8ea087b72afc57b8fc286ab19a42c34321987a0c82142c4af096614ac8aa427b802a005ca96843684d342741f84267802a07544c0422b987a0c720ffd2b709bd07f60cb81951b6507e6a6e91a683ef009403641f5804a00bc6da41ef8b3e17a20e9d42b0bf217f42a741c7a8b20fba0e0c84d0d8a2cd20c0c68d0ae21a1a0b0caf523bd05465118a1f09b225ca08ed0f9213a132426585c50c2104463c886768217186492a40f9821e0bf207ac4af09e612ca05dc9b7003502de373871d285501de30c861713a5)) (q (ReplayFast.packedGroup 6 0x43c4a680bb01f12536087831716c2006a4a4c9e715e50c463aa831113d524963ca8337249d0db6983836c920f029c16148b5924a248448f84d926ae241a442c2b705b1130e442821f2866130a43ec1a725590f4e1e992b91e3d0f4e1e98e5710fa147c811487d87a6395c7dd90250c7e0ad42168f9c87a70f4c6f59257204649cc812858900560f2442490b91f76126c31f941320250f4e00f83d3201240947dd80ff0b2a20348119231149e3aba347c0ff29d510de4bd928e87a7409421b923120460f4c6f5802510f910de1e98deb204a1a3c80782b91cae0acc7ce8fbb011203fc21b468f8d1e00ec9179023204a0f4c6f58eaf004221f64068fba8d1f3abc1e98deb204a395c0ef859522a221443e3868f0165203631f858b155215cca2247e1971e21f21e9c3d324ae408a1e9c02900f2407c7dd8af51d5e06a40d0807f006e4094671858b0c7e0f4c7b89573005e44bca30884b202a449c3f0801b19e20b4488d8f9c87a7126c80985ad0c7e162c6718053282622d486490cf21562c241e994d7287e3e74215901b058a281a05ac089101a1f0489393b5016a0dec40e49398eaa1e643f6492f805e00ac715491d884e117ca4d4543aa860e3c06882bf0a86176c2538c63123a526c495c45f08512476068907690c352f4540886082a7054c95449118e060ac21aac7330e5e1bc41aa490daa72471244bc897079123169db88c5103924062bf857b193123ce31e94448007198c00580031eaa0f22209c8f30825119e23780568683092c26b86a1065a0d02224c1450d021f32209c46707b2104c4e9844891e7119c1ec87570eca23ca453c8a70f06296a453ca650efa299a264c4c907e5224ea2c928f07e120ee01c803524051f5e18e86730b0d1cf6aaa873c8f8717cc150437386e633f23d3c6eb299d1ad601886b48eb32e4c9228aae85bf0b7c88792988e9b1d5c69646ef871a2ed204fc6ef139229a452b848f013d1bbe37785170a2629742478a628ddf27144e7848f12d51a96239895c8c23148c2478b7b0ace1d74a52455fa15651ca0b6c6f902d914ee9a8863118a1095e3aa82568a670e2c1614529a9463c5227fc4ff1c4e39b227fcec71cbe078482f44e58e462dd480244d19ffa1c847ff449989ca1c62248c5af0511110e5d8953a886f165439344358bc225b42a844158be60d9a206c06500350eb63e1814887572bdc6f043818eae47921b3c59328790d7634b953c80ff032403f41f7804a4e340fb42fb9df23bbc1638f0a84bb14ac206842680ff01fc12e815502ba229a146c5990f4d097612e951e814304fc05084ff180509ee35289a4826f05cc0d6412d8d4a046207bc6372921038e8028fb91a063a9a063cf611eda3dbc46b8f5a813f145428b8a5e80bf1344a55897c80af015c3c580e326a9015e02b812d00be2bfca1a809f018e056c0d2815d034e0e441ae853301e647742398a9501ed031e551809f80ae017ca1a8aff025a1e641d989ef013e031c0cf81a7066a0beca7989eb29921894239865913020fba063c799286a2ab4100878d231a0d0c188823d0c42189c7be409f840a0e04063405f80ae27bc02f84730cb22a8c2ef85e3034e027c13d83ee80bf27bc09680570f3211cc32c865b21d6177c2f18cf923ae04dc24884951606056c0cf81a707de0f8c00a805f016104b6096847300ae294c91885e30bbe0a34255911d298a0bd615582ba851b04b457f805708e63544529828d154605740d383ef034a056ca1a92310bbe12943a2852b05ea2da44f642f5802a10dc0ea836705750a365e193b9038e1e64a1a85e30bbe0d0c18882f50c422944014828d07dd0bd629d8610851b1e648f386ef0cb504b602b847314a635440968aa305ea12ac04fc1a707de05540ae81a5033e0cfc2ef8b4f161a1fb43ab9459051a4784456936b013e1d6217ac47300ae04b455181a707de354452985e30bbe129413dc33f169e54e43f6867f28b216c41468587082a4daa096c05708e6294c6a893b9038e1e645e180290cb60d0c0bd83ee80f701ec50b40e3aa7e550202bc4731aa2015c3c584af0cb2196c3d585df0bc618840e394c512a2238202bc12d04f60cfc69883e10796549c55191db095e123c4d18173296a11fc259850f08e618d419286592a722c342f183e90ee61d5c3ff93970e9a17ac11f82f508462a4c1fa83750fae038c02b83ab1a42393c0808de0875739142da8ff080af110c02b83aa81c710d40718105020634846d840e388860eb402bc841106e21b402b80e31239015e4868057125d110e4a98911129a24ac4a489cb251110d622184351126282a21acabb086a157a17ac5291201071e3e781c6825b09ec551833f02e612bc25984730cb22d3ca9c85df0bc62c343ab82f5025a12643eb807d03523c4457f813f0fda27fc037944105791f5e94b921925460e4224cd25705664dfc1f7412d88e62d3c32c827b154605cc1d084af163e126403c807d0f9e06a409683e9064620ec57f911d1e0a03bc3eb4499969e05cc58a83ee85eb11cc257827b15460cfc0b98b0d0cb2178c5a782f525a644743f6893905860aec7a28499019e10fa49cc47304f612bc551833f02e62c3417a92d30cb252d4192851f24ae4bdc2588633123e24e217ac4730cb22d3c0b983a1095e2c7c15d82f5162b516458a42f58cb2178c2ef953907de) (ReplayFast.packedGroup 6 0x11c21790870b325002217c739216d090628f8e6f03be418c92b8e171ff203fc0f090830b960c9412090870e721b8c569846f128a1b5c51142419cde07740f081df1b0a36242cc8240861b166461f42c987321a8c217428da46a248a120c6650042049487f948b108e21340c2811f11924b6c625868b0eea1caa021c5930cca008414690ff24c61c6c38b884710a221243ea804281bb00bc33281250f46460ca4583c70e361c5c423884d0482076408f88c925864b6c6258169259a1a8c4188833105e208c10f88c7061a02142f68b62811b00bc14640439a061874120811f25b606e49618665024a00bc82180dd06b217cc4558043117e16a49cd4043808602343ce40dd8d460e640b48125005e20c4419882f1046238c10f88c718f61b5406e85a90c6e17b4164861e8e5706e4395929f10e623d43a48043043d078e48281e303be39ca482ce6303c241a2474d00d03be39523b5c76b03c60784730476b8ed6419a46fc6652419235e2f9875a917f2c4447486d491232474214480d88be4dda404c7210b26539a3f8c7a30aee0d9a3f0c9bf01010a361468d4a8f47164c34591eb23051db64df87e08ed30d2c1e64763a27220723adc64328bd1d1e27485a107e50b3e30c82ce8e830e8435c85548e7716249308ea10b121b1439d8c4b1d2d1cee75086c50e761d1c2c48ea705663a2c34486631d3e1d0488e47479d4e3a6c39081808e830d2488b82b91c3d1cee8898e788e5b45143a046d186024b0a001c59900051a662ca9124830f08b40c343118eca0c420b7c46923e9054e0b781528aaf1d8c55642938532160c2bd8a6d052504f6129855712d201fc39640b1871602c2072c13d01c919d61d18fb08a631de4559415f801e057a24fc53101a2127a265c6970e75015e91a8f5717861fc45c284cb06fe1d3c02b8a230b960c943cc839d08de1a049098caf2976184c31294b515ba267434c89e315b625145648ad1048619d234cc7750da2237c9ae8a148acf2d3c9ab44cb8fe22f0c5c287991eae097c1ce80570e6219a434c865107ca159c378823d094e067c26586ba8d33196c31084788acf19441f586f1047a4e5c35d405788de015c3f844e58f1a2de2245c6990bca1bb2013c027079221443ea848b15991286013888103be122e005814888ef11dc77484a11b76122c8898e8289433bac754856708ef11dc6dd8ea91dd616542508e2b01fe1392250d2b91d061d1c77585950792212c89384a1056a0ae476b8e951d9a17cc563841f1dcd1d1e01880251d06122c6dd44a188ee36ec7758ea90c8612823a2c0ff0e7f163c2724657902646a43f345d58d9a065c8d5456784fe3ba2272c8fb280113462ca8d248943165401294450be63a5415a92b91d05122e75484771dd2163c775863f091624bc15a8e950942446a245cea908ee3ba4775863f09163b5c2c783c9288a212c2f985f1224e3a5476a860d05663b3439284191dcd122e77584771dd23aa4322844d0b1e1344715892f020644aca22845b2662211c2f985f10856002c04188751d2a3b5452c848b1db5134623b8ee91d5219142c782b51d2a17cc88d88f3094322f486490ab218a2c2416295731d1111de1f58ed725723a0c1f48ed11dd6165475486431dc611dc15a8e950be6446ca2288bd2192431416282c70f9e3a2223bced71dd6190c2ca8e2b125e040c895944508b64cc442385730be610ac00390cf1d2a29641ea84b71db5112e20c844a80bb08cc18f805c87c31de471a43ab8baa139426843818b2a0cba115d1d1135208aa174d19d219a0d0a063c0d1018e485491880291012241213fc025101908e626687450eaa478a063c27f24620ad415c803902aa0ba406391ef117e0e0445640c784fe45642bf82e921360ae490a803902aa2bd40c18239056a25946ca83ab11224e3c06342e985724854101827f034a00e40cf815b2a7a024c9b5815522b215fc57a9231030608e415a833505d225944ae88910962436ca5783f1083e0f8425042e984fe080c0d2819f01264dac91887a284ff00e491792150dda0ae49c882391652485405c4239a46a00e49174203814e0e741d1894d0cae081c95c827f056a0ae41018239083a257464b8cbf191631ac65c8c9d0b320d2c39083cc84730ba411c822708ee1d1a101c2e90eb649643ad80a7257209fc15c894d0ec61cfc10182b5040e195c1cf83a3073a159c49987690962251a2b3cc97197e235c6454203844e0ba43ad82030acd1da605392b90eda09fa174c0a705d21c8e15c8c0a85d31c8c32b894d046a1da41d1839d12a20ba4252804b099a254c4afc98700fe253c49684d31261254e6528b3292a3029c10392b904fe0ad44a88c8b192e235e63588d7197125464a68cbe8e47029c60580a7040e195c4a683a3073a0ad415c80c912ba1c8a4a3cd130e3e343a391c75b0ec61cfc1cf83a3197e322c6568c6b192e1c8c1a588d715c6251c572922315111db615a80a7040e166c1cf83a318fa335c65682c705721d2c68246578eda1d6c32b923105d1253690a82e88f0f0e8c1ce895c8dfb4f9c6cc42e9814e302a0dec6fd05d206f2061c7870646030c4d247719b2e11bc77e4497892e12c42988210805b095403e8079034200b4a10438584aa056c1c280bf817e06ba1c2c15b12be06843b88385254d043e2cc868a81f304d49f1935a8177))) (q (q (ReplayFast.packedGroup 6 0x18b46458bc5089607742cd823507420bac648818d060627544c69257235d112e3918b86875b0eb4217c3a90c590eb6918835487530e8c1ce877086d326fc639435599660d541b492b918650da60158368837f44540df43698b360e7c1ce82b31b3232042ca81bf102243243e288bd276e2fdc40e43558e462ea2188c99100fe29f2175c235044e0e841ce923124ae4e9216fc3a107460e745388aa705be2aaa0fcc5bd03f10b968eb862714f61702140c1912915084635882808413393c0808ff083c74e8400994968293195415f40e38d620a12057c0c700fe0314a32406d8192031a006d2570a3e01b46d8800d245e00740078de1015e0acc6ea8089276e2b343de856f21920a7c162928f0b8902be92b806d1bc2147c0069231015e386c07189bd17f208240a48b291b2a4b9c68b41498e9e43a46cb40e385ca0034917801d001e495cab294510602237c6f440af8a3e0afc03692571bc22dbc006922f002648c42d086e3015e038c4de874f009a1c441a340e38dc6147c15f922f002248c42d091d10482078a057c1d9292e42dc10882a306d229d46b69536815b2ae448b406d85ca0034917801d246202b4057814905d60c4403680ff01c50c4680e8d03210d0bae918925727621b8c175842f071a1cd439887ed08da32d2175c6e3245e004428f92310b420afc0f1831105d62382188c6e32462495c9d885a1245e004428f82bf03c6090449c91e3077a0d0c1118ccb05d714f450441e384d61d3497987ed22e21bbc8658910829302bc918925727620b94006922f003a004c28f85a10292078c8028ff90c3e064c7ed856b10a21f543e384a083c70c4407f806d210e0764a4b90b70c3e176c3a692dd14ea197ca9b4149a45e02bc05682e5001a00742cc814901fe01b4a1d8f7e829316647fc8193004d02be05682e5001a48bc00e80130a3e39bc71e8047032613ac5e387b10f6e15b42cc90ab0fa239d41448149060204948498e54815b0b94006922f001e147cab294510602078c7378e55032604947258571100101b60c980af00da001c00483ad015902be3db87b50fa21f04057814883c748bc00e800d05ca078c07f8ff90326211442887d50f8e4b140a442e5801a48bc00e851f2462495c6dc8e291d4e03fc0f1c5270165003628f923124ae00346dc8e2903c603fc75342418b421b8c12041e3a462003492b8db9245e00740f18e87008e501a0f1c5a1246248bc007800d0a3e38a41728e9317e25594a288be1251e28ec1808ead1e8a19840f18ecf1dc20d541d48ed9025e15ac423811f05d50ea6871871d0cf21b948e891a508de262c48f43558b620f9452c41e3a46200341728e930b4248bc0079565251e3d14a2881e31d5a495c6dc851f1c523b2c0f28ee51d4e2fc400e83cb00920d541d48ed30116281439387bd0b324fec23b86711db10ea6917800f14764a3ca2885bd0022147c91885a116ca526c2a884190a5e125c9dc91d086ab112c9bb42e58a3e4b7c0f1c51f2462003471492571b7248bc00782b31d4e3a4c07f8be3058a0b1c9478e86820b03fc0828e68801b00340f1861d0306199487f9263108e1af408f86d10685078e28f847b03c60ea2120d1fb15d626a41aa41e3a45e003c3719231003a495c9d88241001a495c28f864903c60b940eb85a1057e1b5c2af956514764a3c8e88f4511fe0a9c31a86710de20d5487c87990ca612c482b863327a2132236bcfdb03be393a324d1f11c1d157e0c9855f03be03fc7bc804703ed157e0c981251c7a011ca07447b801a0b949189257276248bc007851f056611ec73a8e4f0dc610bc1c687350e620d1c65a807f252e493494787ed0d4a2d3a23dc2b3001a0b941209257245e007400781e108f6386c8028fad01fe157c94782c517c511ee159923124ae4ec4371842f071a1ce439a8731067e0d1c7fe8cb500fe4a5c9268b3f1c3203fc23d891e885f1b8c15985a12462495c9d8869d15a62824338812307de047449c88e1195e015c0bd8342823b047478e41238ca61944657400d848248bc00e851f0b42495c091842f07a637a472a88e90dc6078415990211f723e6c39c80890d3a128c3309019024e003480883e5202e149c680442f848248c492b93b1245e0074009800f0a3e1684507842f0566187c73a855f1c35187ea4b8387216d157e0c98f85200a3eb402380ff28ea01b42b6855f0f6110be0f181d9075341bc0ef8e7483b30c4433990b70e661cbc11e91d71969048e120922f0026003c28f925702460dd40ef88e91b6254cc50788511c7a1eec02384ea824709049178013001e147c92b842f056607641d481e1024636c2217c8e91c1e398c2cc8a0f03263de4a3a80ff1fb50766120851f24ae0acc1d4812303b238621d4cde91caa3ee47cd81930b3203fc5589153202e01241f2901083b30acc1209257245e004c007851f141e048c6d88de11baa171487f8ab1108e3854864881b0832384a091d22f001e004c50782b3003a147c2e581930c3e048c36b8089085d048e0ec8681064a090c07f810101f632ec65b8f951eda43fc02388470e92048c093821f1fea2104469911d075219241bf84671579187e71e9533008e1eca217c193085e187c71e46d79ebe187e2cc9474885f16643934241a4ae48bc009800f0a3e385c73781df03c2418c8418ff901fe090480e8a0f1efe) (ReplayFast.packedGroup 6 0x26fc59c47bd8ece1e4e3c980250e9e044c3de87870f6e1f0620d8d3e8f6f16643db4793804a044c6c495330f26070442881971b361ff467d800d04de30ea3dec1130b321d245d78ba50f6f225c28c47b3804a00bc59d47938a96151ca3f95328e9715342a5854709ba221c44590cf109a1d2a3c3d1112b0d1d9e3a787490226107c20c8baf172a561c43290d110f6211c87f8b772b2a35aa3a7c767022635842c9874917321d3c60e80310f0d1d3e3b3874917323584089874f16ba00942c987878f0e0f223a7c74917321d9c0898d610e9e074487f8787908e4344ac3841d1a6d1d3e3a4874f17311d9e0898d610b261d245cc8d590a32226442683c9155e43fc0128c1d03a22d743a7c9bf018d1d2608987671ac21d3c6ac871f0e911d3e3b381131ac235542c9802b07921d3c4268d5d11161e1c3c98c1c8f0f00ac2c983c910a21ff43c38d4f11ca12940e847938a96151c26e925724622d740c981d08f0f00acac4476d891e2b721ebc54d0a960f5a3b3c54d0a92151c238845f26862c2a3a7c54b0a8e1b1426d88891add1d2e36583d08383152c2a381c08e9315242a39523277d1cee2e4937a8e5f45049e441c18382352a089cda51982044c6b2872f07ce2dca397cd65022609fc3974699ab0e42bc34c41139a661ccc5b9873b219e211c089918317651cee3a48d6482271ccc5b992b91882359408980c708ee1cec42390cf0e934f241f58d9e8e7700bc1e247338a9a152c02483d1219e211c8d1472f87ca367a393c54d0a9655f2391d3af12b633f223dcad30e6a11ea38ec70b07b62a4437e92b91e5a1c462ca88fb29f51c2e1f28705a57e2a4437e80ff25723c8c9ac8f2c8dfb4ae46df46f1a4d21c4200ac00f002a2b6236bc255238e50b2368c24f2a911b1e32f8b128d4b0a3c9c345978b2e164c797404b80961db20ecc04b03b1090602582408247012c091466980962e32016c04b005902ee02580ba8cbf012c596409b8096026a29dc04b0a7510d602584348277012c09d429180960a420a8c04b02a1099e02582668c93012c3c940b7809602da316c04b1b15187e0258caa8c0f012c65745db80962f4a2ecc04b10a5133e02584ce8baf012c3f745d180961d9a049c04b0125171602586f08b83012c33445ad8096175a2a8c04b0aa1153e025854e8713012c1c4423d809608f211dc04b0475166e4df91ce8ad70b8c22a915a8abf012c3c587050cd115569b4848f2a4914be02587f70aaa11e2169c04b05a617620e9c04b03a5149e28b82471b06451c1dd44a180964e0c38e44978096026c158447b809632d43988ad28897004400c8a60838b05cc0e2442f807227f2206c6ad26d10eb612484b087430e8475243a980aa201a1d1cf8d222e3fc21d0c73b08ed0e7e03f8d9700ae36521cec58924e627c21b6c33f00ae0d0a1b5c7210fe1009e0f0802686ab240413c434b869636dc1aa836d06d60fb21b6c3551d9235bc1ce8e2306aa3b247658e9b0c7e0db42ca884b224e446c15a8e8e873b0d547648ecb1d3618fc1a58db706da00dc1f38ec30b5a3b1c2ca9183109242e42e893a10d8a11da1b6ce7d06da3a6a1c0c595222a206a1b6c3551d920d2c6db8ecb0c7e2e9c1f38ec286d7126c74d43698c7a2b7a1aac3551cfa00c413787fb109e0f1476541cb8b0e0ac438581ca86ab0d2c92b8db686973b2c74d834b04fe3b221a5ce9b1d9616548a888510f8e0d2c71180ff140a001ca7d434ba572147c73e43038b5a181a175c99f06fa259a16fc2e31b210a0e01c842884fb0e6c410424985460dac116836c844f147c15d4207992a1032101c2e101ae041a0d5c25504b20cf2025c59b073e0e841d481ab1922012c1038b871816322c141830318d60ae464b834b1549012e10183a9044e32fc90a804a831b1af4937404b875206ac6488227197e50e4645818d0b1e2f1409292490095089e01583a9035632440c6858f0b364ff43634203805606341d4827d17fd06ae0c685cb040606ac21742038752166c0c685af0b1e0e841ce8b49008e29cc9d4832e83574e8c3fc418d831a06ac101822719020a0c5d4802b1b321bf44d8818d0356080c113839f1a160e74258818d0356080c1138c811b3216541d1839f27ca350c1418ba90116075c5664227844e0a0c1d1839f27ca0da41d1839d0d4a108a113c2bf014e081c60580c90491080e0c68cb3044e080c11ad2310585089e16f822705be32445e28b49032208d216fc2eb120e302a11ac59b1692011c1c08cb8844f08d411381af005106ae14e818d0356080c15f41ab853a063415d829d031a166c1cf83a303560bac6598d0b058e0b7c05382070e96336a0d5c29d031a166c1d083a303560b1c16f80a7040e0d54673895519910d562cd82c7073e0e8ca23874b198906ae11a822707420e746598c9124ae06ac9d742df857e06361aa818d05be168417582b906d21e1c939806284930bac637824918e10b7e60580a706d20e8c1ce895d0c6a0e8c1cf8c0b014e0af49f2802b2572305461c42498b360e841d1839d060628a45018918831b0eb45e2835506ea166c1d0844b014e0da40c68249191618b41758c9124ae0c0c5a4806305be040449a4249873e0e749e09439194632fc093859921fe213446483c717ee544a0c6c44b014e0da45e2839d197207740c693c119464b2c9dd8248831b)) (q (ReplayFast.packedGroup 6 0x546c42887fd04ea4e8c73d466b9b6a040439f4661aa36212c89388f71d1a0acc32843698c7a3a142d7836916fe38821b4ce8506d239ec31e82b51d322e8c7464651a57239ea308c02b004a00c46d4460186c610d2294c66524c50ee689f83b9044a14a22edc2d7056632c22e4c5c92469175e83c872120f517262f38325198e33f22b8c4690c4a23b22b7c7ff0b76263a2aacf431241153612f817318b5152e909859f0f1618022a4c1352671151e03e93388a530acc16a451da1ce04e228cc2d9251d118e23189de89bb3c141c842098ca210a2082c1050411136e2d6905c898743e44ca910c8983542c95c8e331b8a3d4c79d848d81fe4d62243c891057912161c39499153111162228025257214a2240d2b91e2909f685385608003000413e42c980020b22021c00100851186000872a81bb000406e44038002130a07bc00101ed1006000922487fb000497d43fb800210021ebc00116210f460008480879f00049cd43c180024d7210fc001043d0c3e00087ac83c300043f541d180021d420e0c001118d061e00088b2822b000445741138e6a1cc411e410da3be1302064ccfd255a217a062c2d10bb5020638685c88083399c31f8e68800b167c2e2858680030104000800507ca3552000c001000a348a020c041000a4ae46144041822601046ae808108362fb46a2802f0f0e366a020c113000a3554654841b1a76362431f8698800b044c0648115000a010437d8c348083044c06486fb008200141f28c1c800b010408a80c5000a2dac1f28b5c800b00140c9810c822b03140028187032604548898b40822b044c37d80c8818b03240628115274630720c3c005005e152c2a3947f231d031606281152226357208ac3e7008103161f48041800201045ab8d19018a30441f591131a550316000804116ae4e8c064404180020014017854b0a8e064c26e888b109a0f242ca8d2e8013097c9cb40058192001425381d108e200045ea8c17000a1db422f81d0800b000400281d117aa0f9c002800117aa074400483e517d900260028b3b0f662f7c0208009032e2f3a004c0c90a92152c47e8847215621d4243848d02422f248498301061e0022002c0c5155e211c43a90d1019200142cf81150306044c01c80010a9a15242a581c11a9e34642438485091a16ec00581210aee198466681870402100c2c394992ac234da0e0c005022a060c06280010a96151c5578847109a434443a888b1132136c35e81c107ca34720e0c54d0a92152c2438485001604842bb86610806044c06485490a8e12a4a69921303ae1c5428e87c0800b031400280c91ae235742548aaf108e21d4246846119b90456062810d8a96151ca3f8aae8083152c2a3804109b9031600280c51aba48c460e40c5800a00040408c3507ca3042020c5490a96221c4458875109a30b4242400580020014889866b18220f9c60e4005819215242a5804116ba2d7c0408b41155e211c43a8487091a04840028b4c8103044c01c80c700fe045408680c50bad01062c78113004a0f24423887517d601b406485490a9630746118487091a04846038005a93207848494001800200141eb90cf108e01046ae88fd16b90106000800501020f5a002c001000a032402081c11ae2129c5f641c18082001406481c11a9e129c0e841c1a7920206089841b01010106000804103823602020c0010192070402093a3186901062ce874b030600a2000c1130082106c0008081a19e211c040885710c615342a48b670ade0fea040d0b51a9100060898041083615342a4854b0e4e0f441e78007000215b41e4884721a20ff41f58b5a8083044c2a6854b1aaa35842ca8519006626fc1e0874b108e060c86783d10082020228cc73316b900268b08bbe800b15342a4854b0a32121c2428005001114662a6854b10ee21ec42a884d079e0f442b686ca801300242b8919f07a1044e089845f0a8e15340898471158913be308875509dd0786064854d0a92152c2a384a903c111860649499212a15342a4854b0a8e0786253938b21f22c5c2308b00822703240898c3703a1044e06485191a9e128c089802b0a92151c6ac81e10a362264a4445198226560c43d884d23063582277c7530aa90f5e9e4872716d5044e1eb8b910a3213bc5cd811316ee2e64064854d0a92152c3978b7d155e211c8688875176e12142438b8b0aee002ca4c887f08064e2c87c8b9508722c02397c11316ee19ae90a80c887af0f5c867884710b221ec0898b77019215242a584a7173612142438571000a0f221ebc66b02262ddc1eb87271702166c59c466b9742060c2a5854709ba222c4268aaf16fa19ac6b78baa8cd7044c9188b768a33044c5bb84a901911236335812f091913be0898b77094e0322089cb990a96151c5d0802f02262eac2c783c9038221345c8888b09ba064c1f38b3882272e845cc83eb07ca2ce40898b9083831cbc89741138a96151c0c984ef0e4d03263b387930e9203243b3874f0226364c28c8be9018e30bc01881c08a331d9c6c9874f005e07063c387c082271d3c0898519005e1edc5b887bd022600bc3db81c11b11146606487490a321f1461480c717c91f1608980310f6e362228cc74f022614645f98b71018e30ec01881c10f7b0fac6cd45198226166428c4749822616643b38749175e2e9428cd33f0a3103263de80c90e92) (q (ReplayFast.packedGroup 6 0xaf414e83b3081e14cc41d935102ba0d0c92d913b067b0fe42bc415982b200e401a92031651056601a806308de00e401e82c3006a0cf419f8159033e069492d91430bce19642ee843d07220d8411d44bd85260b5225dc3e5098112762ef8d66893300c438344898cc612dc244411199120442246d09d1e225162073c0e725dd081ea4082072979118603787ce822b0454455408d8cca00ac4788125011a43fc68185290c3a211c0ee8775030a047c23092da818b05749b58155018911763ab946e887f160c2bf8297199510be112956c880706742a94331866207fa19cc33900510ffe0d892bb0066202a1d1d215274606c20c0c3a303023fcc9d1952887470fcc0c08ff32a520ffc7d986730a3e48bc00994970692100c72281811fe6074c1d144038a961d1a1ffcfed085e3a746ee8193024a1eba198c4b5193d06060c09528852b0a549dc833e830310bc74e8fed005e060401b92571fde1b148c7852910923ecc85c83ff06aa16347b341818b3210bc74e8fed1bba100c0c995330c3a3fbc4238fb3219206047b39475245e00ec7228fed085e3a740c98bc723fa077c0548feb1fa644744ca83491f1a1f0c7f841819fda3774a99884d11162324428882b0b4210bc74e81930c3a3ecc2cc8655245e10dc08d800f28a255947e181b1038a0c04364890913360cc40c084e12aee2f1a217c42f2a52100c9188fee885f54a490a8af51f863fb42178fef1fe61b1419291f2885f495ca9444038b960fca1ffcfc30d02172c8e643df890a42da18cc9bf23710b964099323231d08ae32f936a82ff05cc98b412d80f201f454e4119893a04646fb80370f3e09e208cd041093a00947e381190b2a0f244259127056a0ae47cf90290be62b1c3ad903d083e40d208cd0411cb6007c08c903f00d23f1c304812d206205fc7cf83e529d640d47ba864308b610ac201417f8b2a1e5a096c04900d21824a7d4119a08209fc7e341158d3e1bd43418775022a4aba030cb29005204b201fc06121c64a3c0bf803f0b4207148e8403f80c20ffc01485bd053205dc9478119007e088c119806107fe00a42de829902ee04b494790e3257e2ca41ef8318807f00fc21f417f8b7a018414c831712ae438c08c817f02ee088c11983ff005204b40c386bd0bce2ca47d785291f9d05fe030956502fe167c172875721c616f41158b3085cb0c5c87182e523a108ae03085bd0c560a5a0bfc22b02fd0c661ff802921c61c72115c59f0dbe018487191d1038a4a3a0bfc5bd063208f400285fd00c208cc28c411987fe438c1ac90e300c20ffc2de8299062e05fc2cd8233044610bc00e803d0072046422e822b12ae00f459492be88bb166c2c4829906021c1484c8429094a4ae47938f19136a0f22217c13100c2006c87185bd05320c5c94782a5085e168457d442fa51e4ce431587570b7a0a64598822a87ff16f454143dfa27e0edc3ab8884879b167c169869114d90da6202933686bf148c277422981a208a217ec2dd075d09ee11e835f0ba1039e073817704f50bce280895f09fd070e4a5886907bd054e17e87228287415c38f9052818b026c456406f8c4e00a458c85470052015c0e2925b0bc6177c03786c305e62d1a037c3eb2a72189ca3487ab002600a40e281a90bbe00640e1925700ae2c640d38cd524b624e40a1813f00de0e4406280d10579050e009814302a62a741c841c38052015c0c181c50352189c58c81a719aa496c1b4933907d6178c2ef81210f5651a493992d305760b0c15380a70b0e0bcc1e693f5038612c43d7834a85e70bcc19f43cda4e6095c47082d119410da60198037058507161ac91ff0ca607141e6845706d243a21e6c3590c4e2c648d982db229604ec67241c586b247fc3aa862726da4ab494a85bd038a0f34672924d054a0a9c03e862726da43c46b343cd806a15220e2c62726da0d640e291ff0eaa4ab43c5879908ae06c49518b6d026a10bc7884369a13a46cc1f740ed81da4dac67243598052018a17fc1b9043e20cc1ac426784ce0a62163cb85005109361be933c830f3b0416381871d6e093420f8e20849b3a6417f8ebf058e061c75b8419049a3ad217fc02b058e061c75b82ff1b6a0f1442887c71d3203fc20c94491d690bfe0c383eb1d6d0b1e74c8ec10b2a0b1c710802b0792212442590b9224e0bfc75f863f181d0bfe0c38eb707d60f946da848d1d650b1e75e8ec10b2a061c75b841b1d6a17c432882b505723a347588725079a1da438c94a309320d2475584e303ea3ae417f8a4722a909d631f93bd0ae6174a0c3cec1030e190c74c4187830e388413a8e8d056a194213ac65104ea36d476085950be6182c45e90c91d320da475f945f218a0b1416387cf1d090da676085f30b2a0da447990c5058a55ca13ac0251d32235c7604187830e36d4080802b014e113474c82751d660ffc7468ec108b653ac2158e85080729642d843ff97f60b1416394591d0909d674c8ec1030e36d402481010056029c2268595078a1d6c9ed842908ba211c42585730a1e433c89393a707fe18320c3c2751d7e00ac053844d179a3b042ca8e9902061344746912b28be117422d9331108e214442585730bda17bc2158007010a433c3e3912707d22964059860d1d663ae4123877907aa12ec0c384bd096e100a13ad51b1096449c3358ec10cc23ac485884771d82) (ReplayFast.packedGroup 6 0xbde1aa800f14590bbe1d48fa485d3102c23c42e588e2321a089d39d022506ce06892fe835f06cc0d7807904550b4616f8215842a4a2214bc52b26e10a2e47c93290599083622f8180817b0c942e4815b0179082e17882f5093900b6106826104aa056c105822d005a26ca106c15b0a7e0832130c15b29a106b64c883450231050e4d486a68197050c82c404d82b609540d686d70196013212bc8d9038108ee20484de8473411445d8118806300940188dbc8407117c1b441fb8c4a118a0f8c455040507be0128ca6838700ac268419b8d2e31320afc485165d02ee2d091d0802f005c0af4051817601420c7c175047106361c582e882b3163c47940f78c7603da0a9c32506e504de239878b121a196c3498cc2822311c40c0405b938e016c27240c3a32e546205cc347067e098409b40b194623922050c51f0cb101d62c782e480b7056401c803d058600d40ae80a1057a02e41f783f3018601d402d818f2179016e00882a700b60f64832405b8b76004c008800f00b6453c66a83470a5602c203ac0c3006a028405c83f307de00e401e82bd094a12a416180130022003c3728151285604442d68f0502a601d417b41518bf217f42a841118dba1b942f285bb00260044a15867f0ebe1c0438783630722335419d81511235030e01a80a101720fcc01c803d057a129425482c3018614f44d6811081870284030803d09520de205cc0a1095201840cd80c3031a0f9405c418d8186066c050803d0952018446e818c8187066c238845f014214f42268039007a0af425284a90a1e0b0c03080350026003c0e183e50bc204440c68585054e0bbc82e91a70185066e238845f08e6028429e844d007200f415e84a50952143c1618061006a004c008800f2a16066c0e183e50bc218041518407124a0cec9ad80c283870b0c1ba83f114de45cc6bc823d0f2a01ea0cdc0a1007a0184a858471094a05741a190f91295063e1bf834682231794a15819b0f2a137412b40c3a5720a2a050c15d007200f401a80110186044415e83f1031a063c2f085e509562244213892b285e17fc0508b2a831f0fbc15e889108e250bc4a54111818600d4253815d007200f403082bd022222420c6c03d006a00e426041178d22074a088c2bd07e2167c1f781110bfe1cec2388ae921b904462cf8b532896178409c40c3807210a401c8111094e00f4009904d057a018400e83e51122138c78980c2822300e401e82bd02220574030801d001e0a0c213892b213211c41f285ff2a0e15ec2d384ab2a16070c0c69510822300e401e84ab091e121a061c3c92572211c7808ef11e190186008800f02ae07bc01c803d057a0b0c0308117031e1abc19b80350022101c26e836302222cfc4ae811b08d6030c21a8bac83df063c0ead3150a7a132a0c7c061031e05741a3418f80c200e401e8117066a063c01a81d50eca0c5435c86b712360fbc1f8847103e10756030803d00720b0c1d98533031e0af41518117002600440f7875f0aae08ec0fd836503aa140c213423b8466315a0fdc2db062608ea0f7c061007200f41618117076a063c15e82a7002214ec8328471089a00e401e8533081e063c15e82a303dd07c61f28d31129613020f7c2bd053a15e20c7c18f107636520c7c061007a00e40098011001e0b0c15e815306c6063c23682bd047a17e4311929b052e1fb20c7c011002600e401e806102a624e401a800f1125054e82e85851ef9018608b803d006a00e4008800f05860af40a98061023610a44d6831b031e0efc9dc815d0952130c492894b0ab22a7a0c7c039007a0af40078011006a045c0a98061135a0c6c1618429040a101c08d930b1651054e01c803d022e00d400985830d6e417418e85bd118101862268039007a0af414e82c303de0d6c0a9815d00c207bc0078039006a00f408b818f057a0b0c67e84c3148a252c08c418f807200f400982bd0586063c37641ef807a018401c82bd022e07bc35794dd054e087437641ef82ba00f403081ef089a00e416183750ee233b427b847d165107be2268039007a0af414e82c313f22c141df837f0af101862268039007a0af414e8117006a004c008800f05de0c6c151806102a727e458283bf0af101860078011007200d401e811700260bbc18d81c506420af41688153044605cc0304153801e004401c8035007a045c00982ef0636071419081f105860f9418f895b0eaa1d740f7815303f64d542034153822e07140f8831f0d6600e401e82bd054600d400981b302a61c120f8c00f007200f415e8a3b05460b0c08b80130fd20c5c26d82310f121e5420381f103f619d2190c1c5007200f415e82a3022e00d4009870b06c2525c3f4857f06421e9c6694361a3aa11641b9431b852e4a6c7be8063063626944ae42ef857a1614153905d052e018c91d89a882b300440078156822f00f401a803902b20d844fc83bf160a0b0c15e837f053a057408b879505de15e221eca2f14662bf451342ef889a122c4d682ee822f2c141df89f9022e15e42268abf2262245a1b0c03d00720b0c0ac8533087a0d8415e83b506fe103c01a800f07e60fc422684e12aba234484c44e1853a12a462f857887c327244e283e1139d10f60ae834286c3056401e803905860dfc15e801106c24a6c1b189b90b0215f42a8836d0bd10d86007956502b200f401c82c306fe))))) (q (q (q (ReplayFast.packedGroup 6 0x247c326824324410046371801107be0012008c0eb00ae1b8c19f81730b3e177c008812324262824a5d8ccb00ee02e4378806f252502e637180eb0b3e015c19f817302ee00440919213297628246658077072211848c091850546071a03bc1a702aa05741f7928d09190046371869308e6152a004c6e300ee02e400491790e720042004c0770b3e03ac3718009067e05cc9d080130172076491893a3252e003c2c2843f000a189c4fb40b98b3e48c4371826b00ee002419f80eb01721d042b740b98dc6167c03b923104d603ac9d191812742004c62a855f05d2497203bd23101d64e8c94b91810dc6002419f89fb047e05cc37880b92742004c2cf8655001a01fc19285cb08f647443a382412a4208c42f4814323f6476c22685b903c61c5462a8f812076257417987730532117c461860d00ee193492988d313d227949714009a46203ac9d192970dc6002402b88b104be0904a90823123f61aec131862c82f74d441f1415f883e0602075c6e3068e057c37180eb23f605de371800481d7057c07586e30b3e14f43c7874d25e645c453a872d04c6313c2dd85bd06860c8c6988223046605dc316878d29a624ac0f9415f8dc6167c0df838d076a181c0af81f50246189c1b6802907de071c0bd41f58dc6167c0df838d23f103ae29f80eb071606fe371834681d71b8c1a3859f0dc603ac97685e881d709643718343042a4bd4a4b80d10521022e4a78931106a24b2041c0d90c2e434c945403f8a42373a005c00b1be637f401f85951b5600ac6ec83db0c864cc422d945f010610ac075400b96a21a0401f8dab00560464005850f083237f46f8808b0be20f948c194a328be37bc42388510eee434443a87c727e24ffc21886f70952128c0c38df5110212dc97491890cce095a005cdfd007e002c213403f8dfa37f415c806d1bb237b40fa83c51096449c01f8df90e4a437c3148df10c86106c6f9403f883a107c6f890d51be5002e6d585950b3e106401f912b108e21d400585bd237a19c43398df51bca2edc2718890801716546d584191bf244ac4268899108e433c01f8dc7037e2b3400583e5112204646f784e329ae22dc28d8df509aa129c7258186837f36ac0f28ded05661c2a01fcdd9083636ac031802b0b2a373c01f81bf1b8d00fe2cf85bd007e0c5c2c38673063619bc2a780bb0df90c6e2cf8765057a0c7c54d43178bf617dc2a783e501761c1218acab9165109c63d08270860709449a042f98d460cac3bf42b19216248428b892685570e1c8d6429592b206020a5c7d50295092e0ad8255238e0ffa10ec22d044a33942ec421584b24682078c7e3106e2cdc99d928881db082c95180f101d9082e31586eb0c5e0872104c24b098a2ef20fbc2151b2104e6354867e826f185c3c18432800b04e402b8473169e001409b81c708ce42dc3f6413988e6004415d8c31058600141a383430f320ef447682211372082c9e64011800a48bc2d084370a3e00440098473057e179c5a7813900ae0cfc3f681f7093a0aac6c341f78b0a0bc41584139aa720afc1a383430f320ef447682210c4226e48eb82f129fd00162338137216e09243138cd524b618d42ef806f0c0e1e643298139001a48bc8bc851f12720a541a3800f003a0014a5b818324321324258842b0cee116c72e8e050b2a23ec0fb4139826e189c92d85df0c0e194c3cc806f216e33541618c3105760a9c24e8939052a0d1c9b6936b23024fd40679338800b04e417c82c305f21c5431a859f0dc61ce40af83030d6a0c5400285eb0971001639c878b0e6217041048004862b393c7dc8ea71e2a3ff4092859d29290c0e2cf86e30e72057c17c84a706063ee478a8ff51ff21d6490d8fe286070be457a87150c6a184431442f98e2a18d400692310c1a230c14cc84f01d20f0a09cc6e3216e484c09181390ce219b414c93a3246203a417c922f001e0fbc18185b1151e0f8ca5d8342860700340c08635085643ac2b88939068e10dc02683ad0c66116a17cd22f001e4e8c3719213024642dc159836d296e0fbc2648f1d127243aa14cc2bd0dc6048c85b8423205e4c74a4d90eb0ae224e420381c6851b01f403c90a325f9085e01b89bf042e031c15c8477005249cc0c18079272216240258b830035085e1469257060600a493982c700f215ec14c821720063fec7288f6f2306356c423863d219e06041f38fe5116e12d42388760842f26fc92b830300520b1c03c92730af60a6418a8d29269e126c1f6844d042e45bc15f829d0af204b4984866908be304a10bd25709360fb4226830300520b1c03c92730af60a6418a8af5064a288c2bf803705660dfc1da839f05f2176c16288cb0eca11fc9ab92ab143e1d8410b87da862b288c12f9391227e260c159875705ae0e7a181c02924e6097c19a8ab50a9a15fc1db813524850a3695c8f5924ae4ae47ac831515ea411c4df80c71cea00ac844828d20fe0f9c843830320e50a3695c8f59062a40144df80c71cea2a84081828c862b00a418a92b924ae3d6218ac23908ee00bc95c8f59001a4224843918f108e433c8558315062e0f4c80290891f0a16bc03c92b91eb200dc24d907300a6535c577947321020c044ec8fac862f4ae47ac800d073a11dc0c191e8862b4ae47ac8477001a0e740c1803706aa47a41e94239847247ca189cbd917ad043e3328721021d) (ReplayFast.packedGroup 6 0x39c00e87210c5200ac92880a1001d007603786590c6a3ccc1a5801d056a00bc2d28fa081cf196431a8f4f08ee007415a802f0b4a3ea2065c0a1003901060378041034a0b0a020c46f018e010495c8f4c80830104237841d018e027c2f886351a41027e95c8f3e808311bc0639085002b039c287806f0cb218d407980150012032c95c80cf245e49443148f4c802b143c037814300de2c1c07980e70a1e1964020846f0d02167c0c09539263207146b6855501a204f415884ad0ce2027c8eb854f0a72134c00a40f381ce143c037865908de031c0798b07034e0604a9c82bb08424c640e28d6d27ca034425387911c3a4e2c1d38948834f143c037814381961d0c51240f388de039c063850f00de196431a800915ea032c95c8f4d1b86009431440e7834a0b0c037c6590c6a06ac03780e7034e063c95c8f4d1e92370c7a7802527de230c4278d4a81cf4ae415b81ab0c6a3d342168ef880df4ae40d5846f00de039c15e818101e6365a037c1ab1e9a01bc15b841d02863be20d5c659057200720a1c5f30c6a108c15c91291b8501be32c8635034e0ae415b92b91e9a3be420e806f1e7e1f3c17d8ab68197050c06541a78cb2063c0da81a509320f2442887fd04de19640c781b50bce069431a800f1e9a3d3c8c1884b224e446c8588f33034e3d1c6338f24834f069477c8659031e3d3c7a68c1b036a039c00783250052069c0d481a11cfe037478d835b135a125a0d2c01d0cb1039e32c818f08ce071200ec0e724ae003c2f3819f086e0034917801d0c6a517c2f98181000a0acc7ae868f1ba5067e92b806281cf33d40c08627058a063c31a800f245e007403081c5001a00141b6945f23060acc18085f3108e0b5c7488fa905ee039a0c7c18f00124e8c031418f83020b0c15e8009038a03cc3b840418b961962007cc530082067c0d292311c4a0024735922f001e063c17b95651ca60c043328800834b495c91881b1031e25ca0cfd2311c4a168471d819f24e636ba0cfce65005e011c27587bb10a20f242ca8e688083060432c80411441063e7328183031e00a46d7418fa57238c403481931c4a48c41f940cd839210342838223019905ee06b81d10802206418288f882ef25144a08511127d059e7f18da11ed905960b281670f51054e51086cf135d05465cf829a8293460c8a88daa807f37f401f8daa825f3b7c7504129825e04a20a1cb430bad048e31f8a20822f02249938d5e81e728ac4c240eb8012119a073d0c9023e357c9618f98818732144359164813b1bb416a8a431445026e2b1842f0ac9025606b82e12471024e00d809b12c9022e8e1805d8f2a458c2f2805d00ff052415d405d82a250ac14e805d0f2a187c576809300fe147c22e407f80fe179c14e879502a250ac02e861f0116024e03f85e70e7a4334984863122de0cf2045c4af0cf22bb43ca84a1250e088411d94fe80bb022c02e841f0469022e1c991c300fe25fc63686dd066e01743ca84270c92022c0d581b3041e117c795408b8f2a470c36e839300fe25fc63684270c9212ac3c680b72856125421d405da462017203fc009238501768e1833707261e5401491e705860aec61889c729a60544ab284c70bc217941f7817b039500e61f283eb0ede017403f83eb001206c40458039018e0304279950b08ae04642cf895d01260a9c151949919d2045c42f40938b3e292c1e682d481170fac004805d012a06c202ec3eb07ca024c04e808b0982002408c80b90bce178436c86df0b3e0acc13c801300ba030c9ba83b912e636540fe40c382324ebc0a980e70fae525c43c834912ba41c202ec59f0012046405c86d90dbe017413c8013001e19cc061827a80bb002421b85e10db201741e640b98db200248e182bf03a619cc0a982d303f1027604983eb012b0f9490a84c081274ae4049851f1e1d024e28f83eb011611cc1f28dc51e763d4c5108049004a165420d94011e820b841c081171df5022e004811907d600240318077801233f458291fa80cf087c40b82ce802b1a84346401180c600260df853d00ce45f4004806701d608841169181002a0fac05c8420801303ac2cf86e30d3a14dc03b809300ce00448e8800900fe0c943408d29012a4bcc15d8c31013a21c492e84ad019e10841f283eb297a4a5ca1691551f0208fc8d6808b02ee4fb204ec01101d61b8c2cf949b019e106c4b7801b00f213a204ac01108f5024e049822500ce167c8be845f05dd024e033859f0dc600448e880eb08f617a44d491fb22d2476c9b984ad22aa238203bc011001211ec16140678b3e1b8c00891d101d6069c0cf81a502b6057403380f316460e249b580951255019e075815d02aa0694253859f0dc600448e881230286019c23d823123f6063c8b4945b12bd019e0a180eb002201fc03383f90301019e0a1812301d605740aa815b034a067c0d384a70b3e1b8c00891d100fe172c22683e520ea0274053809300ce034c8ee8076837f0044569409d81d600441f2815d02aa056c0d281a7094e167c37191d1084e05dc04e825d00ce08b428e8b2a82ef002437185eb14121c54222409d9e56105c04e838882874d7c075412380121b8c008950b23f603ac0ae81550b3e1b8c00891d10d26516c091847b25a9048e03f895c8173004407586e30b3e08c44d484e905de01f40e6866880ef2884453879b139a)) (q (ReplayFast.packedGroup 6 0x1b9c53791730d5a04320f0c44d26ee425a0eec1d103a627e45829309077e077414e81630af107760e98795227e089410582d883b3285451289bd0a4e287a0e9c31503a311cc6ba40bf83a22884021863f000602fc79b941b0ff6213c5578f3683a33bf41528a21056a0acc021863f1cc6032c3a2800281972884021863f00524e8c0c18a6b01962bd457f8cee839b12ec21141cb8736035c0f0416f80c600a42f1816f00c601e41f481a320ea4d5c4c7828d0d8e0ab4477416f83620fa42b3415d8cb2072c0b7815d039a19641f48ce51ef507360758658839705bc0ae80eb036105be0b783590ae20d1a0aec15d21da1e640b78625002e072c1a3806282bb0574312801702aa07ea099c15b16f2006c0998af8839700d43f041c181ce0e3418a4177957205da04ecab9013906fe55c821c836b2ae415841b395720a520d5cab90aa9069e55c88b4834b2ae44bb405f9572017a0cecab91311065655c836e831f2ae42e14163957215620a5cab91b29050e55c84ce827b2ae481c411b9572247a08acab91515040e55c893681ff2ae449a40f3957224f2071cab91281037655c890881932ae449440c79572243a05ccab9124d02ce55c8912815f2ae449f409f84e23342043ca4d138629545878a3e806300c46a5408584e6133203fc523258d014e7c385a51f99004e4c191f28007014c6d68e0f2306212c89380030026010c13a8dda80071af495c8dc10026010c70486c51c22168c6ed80531b5a383c8c1801300fe212c893802b0086000c31f860d28c21c54701841929dd01fe95c91591b8101de8c188470056163c2d284150b9a027a037c4b52321014e00192b91b82383c23a80c70026010c15a8ddb1ba218fc34285a48027258c001847300261af4918834b00060f940298e110a52038c6f340538a3e00241d180b91bd9004e28f8dad245e004c91885a100060f948e885e9046238046e485a700a6383c8c18847219e0f5425a8c9f00120e8c03b8dec8007383c95c8dc100de16840018de716aa021419280090a3e48c4708807f1b5a0d2c2c9829d01b9021603780031bda02145a78b070bce0322042c087144101be0218e0f010a01bc34240038006021e7028ddb0c86383a037c04325723704042802b00da36b2001d2b91b82000c01e922f242a383c0218e11015e36b4a8d884b224e4fbc705806f1bb5000e00180431c1e1a14042ce05078a212c893863d172e15cc9de8dda80074ae46e085a11c0a383c34280030ce6376c321945f07de17ac2dd858680071a1407f80f3083a1a14708834b1c1e381487f80f307ea21443e380ff0a1e4ae46e085a116aa36b46ed86330c86336450680b328be3744043808503ba17ac2f7811503c2225447580031c0e19f452c94c5020631d42dd9556822b383c708834b1c0a43fc425912701fe1a1442380f31bb6190c306871b28be17bc2f685eb1b5a18cc506808707ea21d428792b91b8216845aa81630206381c9ec90f7097e13c444781c0820719f40a094c517a2327a079ce0f1c0a03cc70140ff9c1e381495c8dc10d0a10a46ed86430b4a0ad46e840f3a1aa376a073c53d08e6197491a85df169e14ba05fc5910b163cda04fc637013d02862c5801f0cad027e3018114813310842148099096625fc255828300360f74601406f808609fc31f802b014e518470184190cb218cc08d894280870284073902b013e01bc9d1804280df383483580f300dd010e57a804320d901be730809f00de02fc1a5406fa0d600bc1e2884b224e165404f806f20da4ae437d8f3481cf039c07f80a081cf039c1a59061005e41ac1e288510faa22e482d8195029a0494805867d02420c945fe833081ff039c1a5906b005e41841e288510faa06540a681252016048445c905b064a027c2d1909301fe398420d841f056a00ec570819d0182081a07fc0e7069641ac0179061078a21443ea81951172416c0a580a709461daa079cfd901fe1c42073c0a1064a4854065409f81422ae4835809f1cc2031c1a5802f01e5027e82a8ab901ce3f62021c0a1020641ac1a590ff1096449c42887c7108e047c8648599005e010c939809f20b615fc1f3920f027a1c6c38b81431f4608449f593b51abe148488d900b06a6035c0ee86190a524b0c1e7861c82870d2c021905b20d616643408d09053a037480581410d62327a09ed0ff1096449c86f841920a1040e081834b21fe21443fe826d1e69040e1a5804320b60d2c46d900b028219f41928681005e41845fe81950661039e5d881030cb2250a021c599024e010c70680e7013e41ac83083e72306412c42388750911039e017906b01ce3984079c2b5088616947d140e78b32010c83580e721fe211c43a93d9109a232409386630f46522c1e382371ae5039e87f88510faa00bc45c90608087049c140902b01ce010c07980ff1fb1010e835809f20aa010c80582f71eee2f047ec40f3a1fe211c43a93d9109a232442887c7157202cc053814512e21dac6b985350d4217d44a040e7824e522a065cbfd23e502fe23a80c701434ae479a409f88ea3984063834b0b3243fc425912700df107c20d906720a2502c8354041805209540ad80be803b52d40144015838a071a007d2b90cb2003c0658f4c801f005432c8635001e063c00e8f49083a3bcc04f401d8cb201bc0c7859f056a01fa007c0410c6a) (q (ReplayFast.packedGroup 6 0x4600280111fc63f3401992b91e2a02ec35e8ea7003a37840c8803307ca30147dc8065004207fc25a8c61050a2bb42cf805502c100ce753801d1bc2171c032819100424004366806f03fd004600e8de10066004480040339d4e00746f08fcd0042163c2ea401d80523fe40028a211d4e00741f483eb030221148bf8847027a078486787cf02cd0076240807d03063a9c9d0802f2002463c42490b9200a08e4362861d24e616347dc89011ed900568008ff900230044802859900920cbc0c98ea724621202008c049004a00247e68ff9032e1fcc19787b10f7615b48678851274e211425b8ea7094e3fd2006c00d0901003e2d780fb01fa040400f8047196e163c9379151194e0cbc3be8847215645841438169243e23344698823043e0c2c0959408800b11cc32c80eb0022015c239800508460184817949b002210a431a800f09522d3c0e2804d038e03a494a801d00a5003e239816f0022003c00e801508e600142118173035e018c8ea81a30509007600894b50bce041c03095090622114434a400f88e600142118061205e526c0088635038a013403180790456003c0c34011805200442338358801f00bc029400583a200fc014803f246a0fac2ef85e3000a010401980e700f2003c02b9539038a013400e82b5012e0bd42588d56803b48d4113800f800a00fc91a83eb169e07140e39295009a015ca9c8079001e010400e80610066039c053863505720adc0608a6b0266024402983112a1225bc2288086800b11cc32c803f0096039c1f580050052015c0698a6b056e54e45f7836c807f018c0759234801710747c540039bfa002c00186fc8017048c03686fc800700fc15980030dfa16540a4884b224e048c0058dd900ba067a005c03f0b2a052442591271b56048c0058dff218217c46f880a30bde17b42f585770e42371c01e884d1192211c85590cf0056067c08793251bca1df40ca85cb0b4202d479e8def04262bbc6fa94d70591002e0058194833f2c748588df9095237fa091c063033e37fc0058122833f1bf40d38003033e0acc01f41a7830e0dac6d5819f8dfa061c0ca800b1bfe43fc426884b1192449c40482b90005065603181239bf6048c6ec40b5a306212c8938dd9016a0acc00140b5a162190c1f28df2807f36ac6e78595007e357c408884f029100fe01f8dff001637ec6d58dcf016a06540e140b59b9e36ac2f9802b25f2517a01fc19f1b9e36ac6ce80890be600ac2ca91830b6a445c01f8a0d108e212c12181b92192449c05a81e71abe20743ee82e101ae18643bb94cd102a0f0433282cf0b6640ca0cfcdab1b9e02242f990ff0b6a283442390c925f2357a02ec6350c7e37ec02e80ba832b18fc6ec416587ae0c3c8b08165100905b606b816c831b011c0ae416d837206dc145415d8be6022400f8071215a1ec43da90c9115602d40de87c282b74c542654117889a4a8206ac51722ca227c46c87df113a20b445484550ef20e5c81b835703720eec37c8afd01521ca433287a503960c3c06a811682970cb41044139805e0c32005c009001504661928722821b4d3c0c6410788e6003a069c00902b64f7a033c39b060e0c2403340bd88aa09f408340b78a7a0e0a03fc455246e158202fd30505e209dc536404d81a6052c02680b700ba0012026c0b7140201341708a21160e0b7450b404d816e0134583814a809b3bf4069805d009a00a424d801d0f9e0fac5a781a7252a0c4408c404d821a029c0698efd01ce017c02e804d00fe063c05e94b5036206ac0da814528ee07ac22687df02de227c08d89aa817b3bf4073804d031e043402e80b7032a0454189806d09e9013677e805d144602dc02680bd032904360698efd016e067c16140bd816e010405e811909b2096c0d540d3a46a052a05bca01021a034c05b8771071a2892086c77101f30e2c4de40d38ee20dfc50a40b7815a0b8451082dd016e015c06981ab25b211440308a3e81a702b41708a21296a02de05682e11442017451180b712e6186c3278a1e816f02b402e8a2305c2288416e89750c364c340d5407f9376270416e80c680c311a40ae405f9492284416e80b880bb07440a581d303ba2e1419b807f0012017405b875f0c56017c257806101f204e4a15405f821a43345c280d303ba0cdc98480b70c6218ac03f85b700ba0ecc1c6879503a2099c225841700be43942119097014e0762069c06129d9017e05b862b03ba01fc02e83b30b6e433419b930904ce50ac1c6800903a228845c282c7298612cc3e6850f0c6218ac2258417089a184c1ba832500be25cc20f81f303ea073400682b30c820b5406989bd142a284c50d8a25146e05b20faccbd03261ddc50f90f5143507ce4b9805f07c228dc0f387df113e55d450f410d816e18ac03f8495285502de0ee833700fe154402e83b3261243342f085e50e12099c0ee807f00ba0b5c14e82c70f2a0cdc00486dd19aa02dc1f7844d26120e3486693810af102de84e85bb10f2246c05b8a8680ff077419b879526120b1c1f8909d10f24d4408686db00fe30ac11e85c505b61bbca6a871280ff30ac16383f107e611340ee8795066e42749a8810d0db621e49848b85219a0c9411e85c505b60b5c65886ef0de61c4c0698225053a0dd415b807f00be25cc29594ad084e13f4256814507c210f41cc82ff147a28d462c8a38821b) (ReplayFast.packedGroup 6 0x29ac0bf8039014a4704ab980f52496455420c86b1093600ca025c049007a495c57f800b006e012c03c936b04562db44db91dd009a004a025ccdf291e081442e403d807a012c92b91f2807b012c01b805124ae260c014804d00f205549b591dd115a00f43b2887c80a3012c01b9257130600a40df804d00f20b6425e87652559012e024800b006e0c94939922f15ea00a40c1804b00a2014c00683a1003a275c9ef8055072e0d241c882170d8a01dc7c74055801a41c436291171f2d014e0158037245e013402586bd15ea00a40d481a100f2060c25792730af60e7455a87e5097a024c01a956902421f343b091c9025d014657a8d38809701240148af5096649cc02593df00a2014c39b90c280a70e44096837080a300dc9178a6f1445012e1638a228093002c15f404789620e4c51140098c8a0022022c99901ba1154012404388aa1e0c54288a3119e1f2444e882d102a22a40dd851304a20e6c30c80d703960b3c8b681f1012a487ca3d80450b5e0224055858b02ca0572020c58b00d6231201fc543144900f6026844b054a0a4a01dca17005e09344de4005800a032a01cc005013900d60028a20806700140d94031800a425a017c00502c500ae0028314804f00144f04025800a266a011c005159d00860028ad4803b39440588e4d028a03a48c7884d109214a446490b91c7e0074723893b1c9a163471c401d9c92198ca2a40098c7a0032001d2b30012000c34b81c1071a0e3c1ba80a7003a001450b8a2102c601ec4de80ad143e1aac33d85130ec228641018a1c803b00140b18cec800734e400181550012070400682b70e2a002c0608a6b25723c5c77a8593103a230c4278030800700240e0800d071a0e3c15b8715001600a400e820100b604c408c81d5068e000c7818f870b2e008c04f401d80120704006838d056e1c540ea8029001633f41a38003030e3c0c7c385970042027a008c00b05750026067800b00220024014853d25e630c42a1886114d605544b784ad22aa04fc15580050d9e0c546ab40119a520092004c01d2566002c29e92f30e9a54f434d8c3110c2002400840258a7a1d34a9e86930d36002c15d835d160a45a45468a750686089438193ed1e8a0b6a008c0050576150c1ae84e907e2117c8ef8011009a0a8c37786cf017d0026002835d00124744abc92b50362252c0d6401d800a4acc005853d25e61d34a9e869b18620d74253817d09d2117c00e800923a200e41f2894b26d6115c0b8401d800a0aec2a1835d07e216c4008804d05464d4c3778155068e33f40a9401186ba1d84a85400b80160ae401d853d27421d0a007c0050349002e005804d0df60ad401d82b9001e19542bd801100da12ba008c141223a084c4b291e1055e017a007c0050016013415c80a704920c548b7801c80171bec008800d056a01b400584770e42003a005c6fb0022003415a82b9004a002c7cb8595005e16941e2884710964324868912701a2107c20e853503023fa49ee844f08a650dc059400b801a1bec008872105720ad401283670be617c40054025801a00942bb85f31f2e3e440179198804b0eac610800c80230ae4008851f0085004615c800d056a3e242f9806d069612cc0178010803b034400ac00502c60762008c15902bd003e74585950ec50036240800f001a378401a8af500da3f34727802b0022005418c8059034648543748ff9200a16643648d4b109a23246258fb9026a2db4178957323ba014200acff91eda00346f0800f00da393c0158af51f9a01d492b90008023003c0368e4f001a37840158af51f9a0fac7fc90010d9a00540068de107d640042c7800f15ea3f347fc86cd07ce3f8c0368e4f00560c6402c818309da48548028d4b109a23244458c4b232a3ee47fa84a50d8e2b82006c481001e4854008800d200240143628ff880230074802800f090201b4727801f001a40040088fcd24de15d41fb401d801a400424080111f9a1fd47b688fd109242e49cf8fe300ca003c0368e4f003e49bc2d485ab0ae616fc423811f219200f465b84a71fea1cfc0828101003a0acc7ed80251f7204d41549498804b288c09491c3069a285c3c283fc803b003c2d1806d1c9e00f47ca8089053e464c162834905360544a4c843908050046240800f007a00449d09004802b4d847b640118902003480088fd109242e42c68f6d05ee3ee4332800d200223f442688c90b1e1a22006c5cb001a0f94008400d801e00340368480801b00540068fcc802b041401283c310a21eec7fc819700e5004600a8fe2801f0044007800d2001003e056858f003a00447538de1004243f4423885121561ff49f08f15004e3ee417b8f6d008e4d848b09403001e4e3c18080d71c9e062c01982b507f61e740478f94804f163c00e8ea721fa21443fe8de1004e40149f08f15196e00fc09c8e4f05723f6a013c6810b1e007475390fd10a21eec42390ab015a00441928de1004232dc95c8f15004e3db4023936103de4584a01800f09d601c43be83010d46035c7278185031600cc36982b50f3a239c7ca808f043d009e95c8f150b1e007475390fd10a21f1c3dd8de100421bec727804127ee01c40138fe3000e3ff44408fdb0566128c08e40419d4e00746f081931ff100fe09c808c8067049c0928ff504263ee2008cff9003a37847538fcd004200447b685450fcd)))) (q (q (ReplayFast.packedGroup 6 0x8841118011053a45b440b88a50f9645942b081f10a1e216c05392e11121005622f802e8027000c0268a1f04a200d4004800d0c0a180c002839b0c32035c00a89bd0a2e360c0098c65012a227445480ab01522054416816d22da23e40b285af031900560028715006a002450f934f219a0e2c24f8a2300220a748b68817114a4594a128c46800b2804001c005002a0e345128005002a000c50f851701f1005600180050a1e005498480350012004414e8017160a15e200bc0030a1e005c3a6803500120014001850f002a004414e93090af1005e0028017170a1e5419b808b196200a41344017800a004414e80030a1e00549848035001200cc0028011054e0a74001850f002e1d0c3778343051e11e200bc0030a1e001400a9309006a00242bc4015a69e433468b89f907161d5c919850b2699003e1fa8405001d001600a80030a1e056c0018a1f000a28742888a24800b285c01a82e3000a34541178a17002a033401a82e3143e09442b5927b108221b40e481ed0006143c01a8a1f25063eac1fa8c8501c1005650f8a17006a0b8c511800913ea25cc00a8a1f0006285c01a82e3144600b401b83750ad6287c4de87610a26287400b942e806f287c0018a17006a0b8c5118015005a143c97989bd0a26287468892bd0d9e1d842b5402d806a002450f89f5071e219c4b94015802a00d40048a1705c6287c51189f5000603444b9850f0059005601a8a1705c6001650f803b1449000e50f8035000a285c8508375000600dc1174005a612000c01c801512e6097c19a92050009005601a8a25142a287c128803d028a086c00a89bd0156077c0a380d4807b00d450f9165113e1f7c12891d901f226f400880d10a7e127c4484005a6da097c0b980c50a99000e50f803522ca22a44218003007a2c1450b90a117b60dd41ae8cfd0a821b3c1518c49058200148bd403d800600e450f803522ca22a4421832517b6285c984838d081e00448b482a7044654f423c81e30d4900e65098a1f006a002401c8a1705c642844818375064a0c9c1948a2306ba00f4abb822f275e0e144de403d86ea288c1ae899f01da092c02340398072289400e8a41160900e608689bd2612287c01a82c5001228548b2889f11b21f7c44e882d04a21e0c37c83bb206e476457e835706f643ec8c480ab024a357c1738811101e1f4c464814d0d122094351839922ca227c46c88a111c6208c3ec889d0f061364195830b1c6e156c17c86d50cca049403585cf2806201440187d31192207c0a7868b05da03dc81b401f8c32227445188a9102a1f24467884311f2226c94c864b01420ec200cc0d704a618644b0807f15ce042c05e889d003e162c40a88c522d90006aba889d102a2294454861912f2543c3c18c65012a45b447c801f134e0d3c1a881cb000200640c486c10666209c8b040078f06186494c810b0b9e1b0400085ef0c1e22f486490ab00720a8400380db09220b3a01cc2cd0596037c144403785460042018c5cd0c2a520a015c02b075d00be0ba8411266e0f6493f84930882139c077401b81b21e0c06192710605005e089869b0101003e0638027190a276a004c02f0012045c5114009801e11348ab8a1700364b0406382452566063c00b80f30d421af48bf80dd022a135c0049442802f006c007844d256602e435e91570a1a0d7c29a8a17022a4b0405785630aca031c3aa82230109003e00d844d0062038c00783d92a4e34f41f6817907de03fc2e5806914d62454022400f803611340188297015e038c00b80370a26003a01bc44d002e41f41fa853d003603cc35086bd023600c414b80af01c6420c31e8643006e228444e88e3111a1a1c94e8681020654f405b8375237e285a01bcc8d001f150c0074017803603cc35086bd023611340188297015e038c05c81770dee00dc01c86130c32005c064880d088e0f2c1fa840904ca120c01e800f1aee26aa01ec1d70a7e055c4148ee480731134018829702ee02bc01c853f210500e605c86f701c6003c0ce82470a6233fc1cd8039031d00de00d844d00620a5c05780b90dee05dc07986a10d7a046c071877d0c8618e401b87210a0a46fc0078a170dfe03c4081800100734c2406440378efa18f431c868707a2239c10c88a50ab9006e27c8049007a4acc229877d089a31a4028824f05c600dc2868535013624ac1e58099014e1a0400d8039029627745878ad080730bac4b38647133d006e00d8039152e2b2a028c44d0097455c50b40498a6a00f42298ac10d7a11342b4935f142e264c37082e309ae0d040b58449033100f69598453089a104c5649157142e4b0417189db007a0d7c561403d961e4cec0fb40399586265c20984d7159500de22692c0803b0e341ae401b865a265a008c011057d006630c80d705c20e6c033817a80271864170851728f500169d1801d000a00a403c813a800b0074159803724ae00a403c8013000a050c00d4005803a495c0149273030627cc0908019000a47241d0400580160acc1309257053a126c02683ed05461134002916f006734a42bc4005a4ae1b3c0024013a72200ac009401d801600dc024803d15fe495c019927315ea00a417b85570afe26845358965039e0d240268339001a0e84511801d00aa445c7c94033809200f457f800b00962bb44d080e506fe00a457684af0966495c3768aff19ca) (ReplayFast.packedGroup 4 0x1c006c00d014e109c1fa8c8510da04dc04188410d9a2f6a006c0d90f061b4405e86cd1a3d001e0009373006a00240088a1700061dc450f819b144627d429e8715072a09443c18a771326186406b822913b60014003856b24f62354578913d2292210441c858b0b5e1b340ed821f105a435c3c0804f02b9001e0018a7701ae00d40048011142e1dc450f89f5132600041ba81e525e602f495e84fa800b09443c1916518ca00c48508903113a228c452801f06ee0ca440a88cf000d000600180110ee2285c50f803500120004abb8a7f0086003456b852b000a006c564400d806a287c0088a17000255dc2898ad70a1e000c53f810903ae1e0c004800515924e641fa9281084e12c43df400588be0a5a000c00300221dc450f8251006a0024007800d003a0014009801700021c9401f401d800600440078a17006a287c00e8a7f01a2219c296837514f21444850401d801e005c1ba8866802f00d400180110ee2285c50f825124f61afc512400f800600443b88a17143e094401a8783001227444f186bf05fa2f6c25880010e4a143c437921f2502234c436800e802700d40088a1717b620fc46788410f96002450f878321ae1afc0f8889b243e4a64020899e8023004c6948011071a004a008c0110027004c5124011803a001401a8a1f1636)) (q (ReplayFast.packedGroup 3 0x1e42088370fc60df428a81bb25124cec0f44005815a000400382e30009001e00092b3000e1ee44cf4007800e000400180ad049e002c4b382df08e214d4212842113260fd420282d1132d002e3dc8000800f0004002c7b90049000eaa28001815a000400180110ee2285c50f80350f06002429e815b1446150c0068007000214f400180350012287c0028a7714f2274422f892b0a26002c8424005806a00240088a1700061dc450f80010a7a056c51189f50e2a003c002801912ce276c00a89cc800b144c002400f806a002400880030ee2001c1068ac2800f00040cd8a230a7a000c0088771142e287c01a87830012) (q (ReplayFast.packedGroup 1 0xc013837d0ef602b41d2802a800b00042388003004e4acc5128005015a093c41e8883000e008429282e514464e049a3835f0ea6088401184650a11) (ReplayFast.packedGroup 0 0x84710002012c05680010006002417181108007001400092b3144a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31746 : (runProg 6 (evenMask 217) (s31746,get4 s31746 0) p31746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h84 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4197 u20 20) u26 26) u84 84) u90 90)
  have u81 := (R (R (R (R Z4198 u20 20) u26 26) u84 84) u90 90)
  have u33 := (R (R (R (R Z4199 u20 20) u26 26) u84 84) u90 90)
  have u97 := (R (R (R (R Z4200 u20 20) u26 26) u84 84) u90 90)
  have good : Claims4 f s31746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R Z7564 u88 88) u118 118),(R u1 Z3 1)⟩,⟨Z714,(R (R (R (R Z5208 u20 20) u26 26) u84 84) u90 90),Z714,Z714⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6179 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2750 u118 118),Z6830,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z188 u84 84),Z3718,(R Z7842 u118 118),(R Z188 u84 84)⟩,⟨Z936,Z5431,Z936,Z936⟩,⟨Z2095,Z6338,Z2095,Z2095⟩,⟨Z2965,(R Z7048 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨Z1341,Z5823,Z1341,Z1341⟩,⟨Z2340,(R Z6514 u108 108),Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z7202 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z562,(R (R Z4935 u20 20) u84 84),Z562,Z562⟩,⟨Z1529,Z6039,Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R Z6679 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z7391 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R Z7628 u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z742 79),(R (R (R (R Z5232 u20 20) u26 26) u84 84) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6210,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u127 Z2834 127),Z6889,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5506,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2135 u97 97),(R Z6376 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3024 63),(R (R Z7090 u88 88) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R (R Z4780 u20 20) u84 84),Z406,Z406⟩,⟨Z1392,Z5859,Z1392,Z1392⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6582 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3195,Z7227,Z3195,Z3195⟩⟩,⟨⟨Z599,Z5006,Z599,Z599⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),Z6708,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3320,Z7437,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R (R Z7680 u108 108) u118 118),Z88⟩,⟨(R u15 Z759 15),(R (R Z5262 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,Z6231,Z2019,Z2019⟩,⟨Z2874,(R Z6947 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3813,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z5560 u26 26) u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2210,(R Z6399 u88 88),Z2210,Z2210⟩,⟨Z3080,(R Z7116 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4822 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1443 u90 90),Z5963,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u106 Z2393 106),Z6616,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3227 u118 118),(R Z7267 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5062 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6108,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6753,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R Z7504 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R Z7724 u108 108),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),(R (R Z5304 u20 20) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z2058 102),Z6282,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,Z6989,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),Z3859,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1192,Z5700,Z1192,Z1192⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6444 u118 118),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3110,(R (R Z7165 u108 108) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z506 u90 90),Z4901,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1481,Z6008,Z1481,Z1481⟩,⟨Z2479,(R Z6647 u118 118),Z2479,Z2479⟩,⟨(R u127 Z3255 127),(R Z7307 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,(R (R Z5112 u26 26) u90 90),Z689,Z689⟩,⟨(R u100 Z1800 100),Z6148,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2681 100),(R (R Z6804 u88 88) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3455,(R Z7536 u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7577,(R u1 Z9 1)⟩,⟨Z718,(R (R Z5216 u20 20) u84 84),Z718,Z718⟩,⟨(R u102 Z1901 102),Z6184,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2775 u22 22),(R Z6834 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3726,(R Z7852 u118 118),(R u1 Z200 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z5453,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6348,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7067,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z378,(R (R Z4737 u26 26) u90 90),Z378,Z378⟩,⟨Z1351,Z5827,Z1351,Z1351⟩,⟨Z2344,Z6521,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z7207 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,Z4962,Z573,Z573⟩,⟨Z1536,(R Z6048 u88 88),Z1536,Z1536⟩,⟨Z2541,(R (R Z6683 u108 108) u118 118),Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7400 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,(R Z7638 u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z746 79),(R (R Z5236 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z6215 u108 108),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z2846 127),(R Z6899 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z249,Z3764,Z249,Z249⟩,⟨(R u86 Z1057 86),(R (R Z5515 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2181 106),(R (R Z6383 u88 88) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3045 127),(R Z7094 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4799 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1401,Z5869,Z1401,Z1401⟩,⟨Z2378,Z6588,Z2378,Z2378⟩,⟨Z3200,(R Z7233 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z608,Z5031,Z608,Z608⟩,⟨Z1627,Z6090,Z1627,Z1627⟩,⟨(R u49 Z2595 49),Z6714,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,Z7473,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7697,(R u1 Z92 1)⟩,⟨(R u15 Z763 15),(R (R Z5267 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2028,(R Z6240 u88 88),Z2028,Z2028⟩,⟨Z2882,(R (R Z6954 u88 88) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3823,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1148,(R (R Z5565 u26 26) u90 90),Z1148,Z1148⟩,⟨(R Z2236 u108 108),Z6406,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,Z7125,Z3087,Z3087⟩⟩,⟨⟨(R Z481 u42 42),Z4851,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1447,(R Z5974 u88 88),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7274,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5069 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6119,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2645,Z6768,Z2645,Z2645⟩,⟨Z3395,(R Z7508 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3682,(R Z7728 u118 118),Z141⟩,⟨Z810,(R (R Z5309 u20 20) u84 84),Z810,Z810⟩,⟨(R u100 Z2062 100),Z6292,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2930 49),(R Z7020 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1254,Z5727,Z1254,Z1254⟩,⟨Z2313,Z6452,Z2313,Z2313⟩,⟨Z3119,Z7171,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z518 15),Z4910,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z6016,Z1491,Z1491⟩,⟨Z2504,(R Z6654 u108 108),Z2504,Z2504⟩,⟨(R u127 Z3259 127),(R Z7316 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z5144,Z695,Z695⟩,⟨(R u100 Z1854 100),Z6155,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u84 84),(R Z6816 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3462,(R Z7545 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7603 u118 118),(R u65 Z20 65)⟩,⟨Z722,(R (R Z5221 u20 20) u84 84),Z722,Z722⟩,⟨Z1911,Z6199,Z1911,Z1911⟩,⟨(R (R Z2779 u22 22) u38 38),Z6838,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z963,Z5463,Z963,Z963⟩,⟨(R u106 Z2112 106),(R Z6354 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),Z7075,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z390,Z4757,Z390,Z390⟩,⟨Z1371,Z5831,Z1371,Z1371⟩,⟨Z2351,(R Z6528 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z7211 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R (R Z4968 u26 26) u90 90),Z579,Z579⟩,⟨(R Z1549 u90 90),Z6067,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2545 49),Z6692,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R Z7407 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3593,(R Z7655 u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u79 Z750 79),(R (R Z5244 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,Z6220,Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6910,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3773,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1075 u81 81),(R (R Z5521 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6388 u88 88),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3056 127),Z7107,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1417 u26 26),Z5918,(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R u102 Z2383 102),(R Z6596 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3210,Z7240,Z3210,Z3210⟩⟩,⟨⟨(R Z615 u108 108),Z5046,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1631,(R Z6096 u118 118),Z1631,Z1631⟩,⟨(R u49 Z2607 49),(R Z6729 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3351,(R Z7490 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,Z7709,(R u1 Z103 1)⟩,⟨(R u15 Z767 15),(R (R Z5289 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2039,Z6248,Z2039,Z2039⟩,⟨Z2891,(R Z6958 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3830,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1167,(R (R Z5576 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨Z3093,Z7144,Z3093,Z3093⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4857,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1456,Z5981,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6632,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7284 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5088 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6124,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2668 u36 36),Z6782,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3417,(R Z7513 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3690,(R Z7790 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5418 u26 26) u90 90),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6302,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u113 Z2946 113),Z7031,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z5741,Z1274,Z1274⟩,⟨Z2319,Z6472,Z2319,Z2319⟩,⟨(R Z3123 u108 108),(R Z7183 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4922 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1497,(R Z6023 u118 118),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6663,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z7331,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,Z5166,Z703,Z703⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6162 u118 118),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u49 Z2706 49),Z6821,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,(R (R Z7550 u88 88) u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7621 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z729 15),(R (R (R (R Z5227 u20 20) u26 26) u84 84) u90 90),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u102 Z1952 102),Z6204,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2815 63),(R Z6879 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5497,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u106 Z2119 106),(R Z6360 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3005 106),(R Z7083 u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4771 u20 20) u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1387,Z5854,Z1387,Z1387⟩,⟨(R (R Z2369 u38 38) u42 42),Z6575,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3185,Z7215,Z3185,Z3185⟩⟩,⟨⟨Z588,(R (R Z4975 u26 26) u90 90),Z588,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6075,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6702 u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3299 127),Z7416,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z7671 u118 118),(R u65 Z66 65)⟩,⟨(R u79 Z754 79),(R (R Z5254 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2004,(R Z6226 u118 118),Z2004,Z2004⟩,⟨Z2862,(R Z6918 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z275,Z3795,Z275,Z275⟩,⟨(R u86 Z1119 86),(R (R Z5534 u26 26) u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2193,(R (R Z6394 u88 88) u118 118),Z2193,Z2193⟩,⟨(R u127 Z3063 127),Z7112,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4815 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,Z5955,Z1430,Z1430⟩,⟨(R u102 Z2388 102),(R Z6610 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3222,Z7258,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),Z5054,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),Z6103,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2622 113),(R Z6746 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,(R (R Z7499 u88 88) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,Z7717,(R u65 Z117 65)⟩,⟨(R u79 Z787 79),(R (R Z5300 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6272,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6975,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R (R Z5581 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2261,Z6436,Z2261,Z2261⟩,⟨Z3099,(R Z7161 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z496,Z4881,Z496,Z496⟩,⟨Z1471,Z5996,Z1471,Z1471⟩,⟨Z2465,Z6639,Z2465,Z2465⟩,⟨(R u127 Z3251 127),(R Z7292 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,(R (R Z5104 u26 26) u90 90),Z676,Z676⟩,⟨(R u100 Z1796 100),Z6140,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6794 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3434,(R Z7519 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3701,(R Z7828 u118 118),(R u100 Z176 100)⟩,⟨(R (R (R Z914 u81 81) u84 84) u90 90),(R (R Z5426 u26 26) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90)⟩,⟨(R u102 Z2072 102),(R Z6330 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2955 113),(R Z7039 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨(R (R Z1283 u81 81) u90 90),Z5748,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2330,Z6484,Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z7195,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4931 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,Z6032,Z1504,Z1504⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6674 u108 108),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3267 63),(R Z7351 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,Z5180,Z708,Z708⟩,⟨Z1886,Z6172,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6825,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3493,(R (R (R Z7559 u88 88) u108 108) u118 118),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R Z7565 u88 88),(R u1 Z4 1)⟩,⟨Z715,(R (R Z5209 u20 20) u84 84),Z715,Z715⟩,⟨(R Z1897 u33 33),(R Z6180 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2755,Z6831,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3719,(R (R Z7844 u108 108) u118 118),Z194⟩,⟨Z937,Z5432,Z937,Z937⟩,⟨Z2096,Z6340,Z2096,Z2096⟩,⟨Z2966,Z7052,Z2966,Z2966⟩⟩,⟨⟨Z369,Z3886,Z369,Z369⟩,⟨Z1343,Z5824,Z1343,Z1343⟩,⟨Z2341,(R Z6516 u108 108),Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R Z7203 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z565,(R (R Z4936 u20 20) u84 84),Z565,Z565⟩,⟨Z1530,Z6040,Z1530,Z1530⟩,⟨(R u113 Z2531 113),(R Z6680 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z7395 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7631,(R u1 Z38 1)⟩,⟨(R u79 Z743 79),(R (R (R (R Z5233 u20 20) u26 26) u84 84) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6211,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u127 Z2837 127),Z6890,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),Z5507,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2168 106),(R Z6378 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3025 63),(R Z7091 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4781 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z5860,Z1393,Z1393⟩,⟨(R u106 Z2375 106),(R Z6583 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3196,Z7229,Z3196,Z3196⟩⟩,⟨⟨Z602,Z5008,Z602,Z602⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),(R Z6710 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3322,Z7441,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7681 u108 108),(R u1 Z89 1)⟩,⟨(R u15 Z760 15),(R (R Z5264 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2024,Z6232,Z2024,Z2024⟩,⟨Z2875,(R Z6948 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u86 Z285 86),Z3816,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R Z5561 u26 26) u90 90),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2212,(R Z6400 u88 88),Z2212,Z2212⟩,⟨Z3083,Z7119,Z3083,Z3083⟩⟩,⟨⟨Z455,(R (R Z4823 u26 26) u90 90),Z455,Z455⟩,⟨(R (R Z1444 u84 84) u90 90),Z5964,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u102 Z2394 102),Z6618,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3228 u118 118),Z7269,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5065 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6112,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6757,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R Z7505 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R (R Z7725 u108 108) u118 118),(R u65 Z129 65)⟩,⟨(R u79 Z792 79),(R (R Z5306 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z2059 102),Z6284,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2920 49),(R Z6990 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1202,Z5704,Z1202,Z1202⟩,⟨Z2295,Z6446,Z2295,Z2295⟩,⟨Z3112,(R Z7166 u108 108),Z3112,Z3112⟩⟩,⟨⟨Z512,Z4902,Z512,Z512⟩,⟨Z1482,(R Z6010 u108 108),Z1482,Z1482⟩,⟨(R Z2501 u108 108),(R Z6648 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7308 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,(R (R Z5114 u26 26) u90 90),Z690,Z690⟩,⟨(R Z1817 u97 97),(R Z6150 u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u100 Z2685 100),(R Z6805 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3456,(R (R Z7537 u88 88) u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,Z7585,(R u1 Z12 1)⟩,⟨Z719,(R (R Z5218 u20 20) u84 84),Z719,Z719⟩,⟨(R u102 Z1905 102),Z6186,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6835,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3729,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z943 u17 17),Z5458,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6350 u88 88),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7068 u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z380,(R (R Z4751 u20 20) u84 84),Z380,Z380⟩,⟨Z1364,Z5828,Z1364,Z1364⟩,⟨Z2345,Z6522,Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7208 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z576,Z4964,Z576,Z576⟩,⟨(R u86 Z1540 86),Z6051,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2542 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7403 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3587,Z7640,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z747 79),(R (R Z5239 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z6216 u108 108),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6900,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z258,Z3765,Z258,Z258⟩,⟨(R u86 Z1058 86),(R (R Z5518 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6384 u88 88) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3049 127),Z7095,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4802,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,Z5870,Z1404,Z1404⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6591,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3201,Z7235,Z3201,Z3201⟩⟩,⟨⟨Z612,Z5042,Z612,Z612⟩,⟨Z1628,Z6091,Z1628,Z1628⟩,⟨(R u49 Z2596 49),Z6719,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7486 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7702,(R u1 Z100 1)⟩,⟨(R u15 Z764 15),(R (R Z5286 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,Z6242,Z2029,Z2029⟩,⟨Z2883,(R Z6955 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u86 Z290 86),Z3826,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1151,(R (R Z5572 u26 26) u90 90),Z1151,Z1151⟩,⟨(R Z2237 u108 108),Z6416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3088,(R Z7126 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4853,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1452,(R Z5976 u88 88),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z7275,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5070 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨Z2647,(R Z6777 u118 118),Z2647,Z2647⟩,⟨Z3397,(R Z7509 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3684,(R Z7730 u118 118),Z152⟩,⟨Z864,(R (R Z5310 u20 20) u84 84),Z864,Z864⟩,⟨(R u100 Z2063 100),(R Z6294 u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2932 49),Z7021,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5738,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2316,Z6460,Z2316,Z2316⟩,⟨(R Z3120 u108 108),(R Z7172 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4915,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,Z6019,Z1494,Z1494⟩,⟨(R Z2505 u108 108),(R Z6655 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7317 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,Z5145,Z696,Z696⟩,⟨(R u100 Z1863 100),Z6156,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2700,Z6817,Z2700,Z2700⟩,⟨Z3463,(R Z7546 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7604,(R u65 Z21 65)⟩,⟨Z723,(R (R (R (R Z5222 u20 20) u26 26) u84 84) u90 90),Z723,Z723⟩,⟨Z1912,Z6200,Z1912,Z1912⟩,⟨Z2806,(R Z6861 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5484,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u106 Z2113 106),(R Z6355 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2997 106),(R Z7080 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z392,Z4764,Z392,Z392⟩,⟨Z1375,Z5833,Z1375,Z1375⟩,⟨Z2352,Z6530,Z2352,Z2352⟩,⟨Z3175,(R Z7212 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z580,(R (R Z4971 u26 26) u90 90),Z580,Z580⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u49 Z2546 49),(R Z6695 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R Z7408 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7662 u108 108),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),(R (R Z5246 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2001,Z6222,Z2001,Z2001⟩,⟨Z2855,(R Z6912 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3774,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1107 86),(R (R Z5528 u26 26) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6390 u88 88),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3057 127),Z7109,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4812,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5934 u108 108),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2384,Z6599,Z2384,Z2384⟩,⟨Z3215,Z7241,Z3215,Z3215⟩⟩,⟨⟨(R Z616 u108 108),Z5047,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1644,Z6099,Z1644,Z1644⟩,⟨(R u49 Z2609 49),(R Z6734 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,(R Z7494 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z7714,(R u1 Z104 1)⟩,⟨(R u15 Z768 15),(R (R Z5290 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2040,Z6260,Z2040,Z2040⟩,⟨Z2902,Z6964,Z2902,Z2902⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨Z1168,(R (R Z5577 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2248,(R Z6430 u108 108),Z2248,Z2248⟩,⟨Z3094,(R Z7150 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z486,Z4858,Z486,Z486⟩,⟨Z1464,Z5984,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6634 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5094,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6128,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2669 u20 20),Z6786,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3418,(R Z7515 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3691,(R Z7796 u118 118),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5419 u26 26) u90 90),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6304,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u113 Z2947 113),(R Z7032 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,Z5743,Z1277,Z1277⟩,⟨Z2326,(R Z6474 u108 108),Z2326,Z2326⟩,⟨Z3124,(R Z7186 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R (R Z4923 u20 20) u26 26) u84 84) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,Z6027,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6664,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7332,Z3264,Z3264⟩⟩,⟨⟨Z704,Z5167,Z704,Z704⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z6163 u118 118),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u49 Z2707 49),Z6822,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,(R Z7551 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3553,Z7622,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z730 15),(R (R (R (R Z5229 u20 20) u26 26) u84 84) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1954 102),Z6205,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2824 63),(R Z6883 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z969 u81 81),Z5502,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2122,(R Z6368 u88 88),Z2122,Z2122⟩,⟨(R u106 Z3008 106),(R Z7084 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4773 u20 20) u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1388,Z5855,Z1388,Z1388⟩,⟨(R (R Z2370 u38 38) u42 42),Z6576,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3188,Z7220,Z3188,Z3188⟩⟩,⟨⟨Z590,(R (R Z4976 u26 26) u90 90),Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6079,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6703 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3300 127),(R Z7421 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R Z7673 u108 108),(R u65 Z67 65)⟩,⟨(R u79 Z755 79),(R (R Z5256 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2006,(R Z6227 u118 118),Z2006,Z2006⟩,⟨Z2870,Z6925,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z276 86),Z3799,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R Z5538 u26 26) u90 90),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2203,(R (R Z6395 u88 88) u118 118),Z2203,Z2203⟩,⟨Z3068,(R Z7113 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4818 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1439,Z5959,Z1439,Z1439⟩,⟨(R u102 Z2389 102),(R Z6611 u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3224 u118 118),(R Z7260 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5058 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,Z6104,Z1655,Z1655⟩,⟨(R u113 Z2623 113),Z6747,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,(R Z7500 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z7720,(R u65 Z118 65)⟩,⟨(R u79 Z788 79),(R (R Z5301 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6276 u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6977 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1180 u88 88),(R (R Z5583 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6438,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3101,Z7162,Z3101,Z3101⟩⟩,⟨⟨(R u106 Z498 106),Z4889,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1478,Z5999,Z1478,Z1478⟩,⟨Z2476,Z6640,Z2476,Z2476⟩,⟨(R u127 Z3252 127),(R Z7293 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z680,(R (R Z5107 u26 26) u90 90),Z680,Z680⟩,⟨(R u100 Z1797 100),Z6143,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6795 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3437,(R (R Z7520 u88 88) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3703,Z7829,(R u100 Z180 100)⟩,⟨Z917,(R (R Z5427 u26 26) u90 90),Z917,Z917⟩,⟨(R u100 Z2073 100),(R Z6332 u108 108),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2956 113),Z7041,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨(R (R Z1285 u81 81) u90 90),Z5749,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2331,(R Z6487 u118 118),Z2331,Z2331⟩,⟨(R u63 Z3136 63),(R Z7197 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4932 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6034,Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z6675 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z7380,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,Z5182,Z709,Z709⟩,⟨(R (R Z1892 u33 33) u38 38),Z6174,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),Z6826,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,(R (R Z7560 u88 88) u108 108),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R (R Z7566 u88 88) u118 118),(R u1 Z5 1)⟩,⟨Z716,(R (R Z5211 u20 20) u84 84),Z716,Z716⟩,⟨(R u102 Z1899 102),Z6182,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,Z6832,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R (R Z7846 u108 108) u118 118),(R u1 Z195 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z5439,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6344 u118 118),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R Z2986 u42 42),Z7056,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z372,Z4733,Z372,Z372⟩,⟨Z1349,Z5825,Z1349,Z1349⟩,⟨Z2342,Z6518,Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z7204 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,(R (R Z4952 u26 26) u90 90),Z567,Z567⟩,⟨(R u86 Z1534 86),Z6044,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),(R (R Z6681 u108 108) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7397 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3578,(R Z7632 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z744 79),(R (R (R (R Z5234 u20 20) u26 26) u84 84) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6212,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2840 127),Z6894,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3762,Z244,Z244⟩,⟨(R u86 Z1052 86),(R (R Z5509 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2169 106),(R Z6380 u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3036 63),(R Z7092 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4782 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z5861,Z1394,Z1394⟩,⟨(R u102 Z2376 102),(R Z6584 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3197,Z7231,Z3197,Z3197⟩⟩,⟨⟨Z603,Z5010,Z603,Z603⟩,⟨Z1606,Z6087,Z1606,Z1606⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6711 u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3323,Z7471,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7685 u118 118),(R u1 Z90 1)⟩,⟨(R u15 Z761 15),(R (R Z5265 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2025,Z6236,Z2025,Z2025⟩,⟨Z2878,(R Z6952 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u86 Z287 86),Z3817,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1129,(R (R Z5562 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2214,Z6402,Z2214,Z2214⟩,⟨Z3085,Z7120,Z3085,Z3085⟩⟩,⟨⟨Z459,(R (R Z4825 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1445 u84 84),Z5966,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2401,Z6619,Z2401,Z2401⟩,⟨(R Z3229 u118 118),(R Z7270 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5067 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6114 u88 88),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u113 Z2635 113),(R Z6759 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R Z7506 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R Z7726 u108 108),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),(R (R Z5307 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z2060 102),(R Z6288 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2921 49),(R Z7017 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5706,Z1235,Z1235⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨Z3115,(R Z7168 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4904 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1483,(R Z6012 u108 108),Z1483,Z1483⟩,⟨(R Z2502 u108 108),Z6651,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7309 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z5142,Z691,Z691⟩,⟨(R u100 Z1850 100),(R Z6151 u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2687 100),Z6806,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3458,(R Z7538 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3521,(R Z7586 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z720,(R (R Z5219 u20 20) u84 84),Z720,Z720⟩,⟨(R u102 Z1906 102),Z6188,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6836,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z960,Z5460,Z960,Z960⟩,⟨(R Z2109 u33 33),(R Z6352 u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7070,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z383,Z4753,Z383,Z383⟩,⟨Z1366,Z5829,Z1366,Z1366⟩,⟨Z2347,Z6524,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z7209 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z577,(R (R Z4966 u26 26) u90 90),Z577,Z577⟩,⟨(R u86 Z1541 86),Z6052,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2543 49),(R Z6686 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R Z7404 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7641 u118 118),(R u1 Z43 1)⟩,⟨(R u79 Z748 79),(R (R Z5241 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1978,Z6218,Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6903 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3767,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1059 86),(R (R Z5519 u26 26) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6386 u88 88),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3050 127),(R Z7105 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4807,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,Z5886,Z1413,Z1413⟩,⟨(R u106 Z2381 106),Z6592,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3203,(R Z7236 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R Z613 u108 108),Z5043,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1629,Z6092,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6720,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7488 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z7703 u118 118),(R u1 Z101 1)⟩,⟨(R u15 Z765 15),(R (R Z5287 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨Z2884,(R Z6956 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u102 Z291 102),Z3828,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1153,(R (R Z5573 u26 26) u90 90),Z1153,Z1153⟩,⟨(R Z2238 u108 108),Z6423,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,Z7127,Z3091,Z3091⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4854,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1454,Z5979,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6628,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7276 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5071 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,Z6121,Z1783,Z1783⟩,⟨Z2652,(R Z6779 u88 88),Z2652,Z2652⟩,⟨Z3399,(R (R Z7510 u88 88) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3686,Z7731,(R Z163 u36 36)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z5311 u20 20) u84 84),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z2065,(R Z6296 u88 88),Z2065,Z2065⟩,⟨(R u113 Z2940 113),(R Z7027 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5739,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2317,Z6464,Z2317,Z2317⟩,⟨(R Z3121 u108 108),(R Z7174 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4917,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,Z6020,Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R Z6656 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,Z5146,Z697,Z697⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z6159,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u49 Z2701 49),Z6818,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3464,(R (R Z7547 u88 88) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7611,(R u65 Z24 65)⟩,⟨(R u15 Z726 15),(R (R (R (R Z5223 u20 20) u26 26) u84 84) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1913,Z6202,Z1913,Z1913⟩,⟨(R u63 Z2811 63),(R Z6867 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5495,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u106 Z2115 106),(R Z6356 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3002,Z7081,Z3002,Z3002⟩⟩,⟨⟨Z394,(R (R Z4769 u20 20) u84 84),Z394,Z394⟩,⟨Z1376,Z5835,Z1376,Z1376⟩,⟨Z2358,Z6532,Z2358,Z2358⟩,⟨Z3177,(R (R Z7213 u88 88) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z581,(R (R Z4973 u26 26) u90 90),Z581,Z581⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6071,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6696 u118 118),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3297 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R Z7668 u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),(R (R Z5252 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2002,Z6223,Z2002,Z2002⟩,⟨Z2859,Z6914,Z2859,Z2859⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3793,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1108 86),(R (R Z5529 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2189,(R Z6391 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z7110,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4813 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R Z5935 u108 108),Z1426,Z1426⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6600,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3216,Z7245,Z3216,Z3216⟩⟩,⟨⟨(R Z617 u108 108),Z5049,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1645,Z6100,Z1645,Z1645⟩,⟨(R u49 Z2610 49),Z6736,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3353,(R (R Z7496 u88 88) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z7715,(R u65 Z115 65)⟩,⟨(R u79 Z785 79),(R (R Z5291 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2050,Z6264,Z2050,Z2050⟩,⟨(R Z2906 u118 118),(R Z6969 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),(R (R Z5578 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2249,(R Z6432 u108 108),Z2249,Z2249⟩,⟨Z3096,Z7151,Z3096,Z3096⟩⟩,⟨⟨(R u106 Z489 106),Z4877,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1465,Z5985,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6635 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7290 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R (R Z5102 u26 26) u90 90),Z669,Z669⟩,⟨(R (R Z1789 u33 33) u36 36),Z6135,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6791 u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3420,(R (R Z7517 u88 88) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3697,(R Z7824 u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5420 u26 26) u90 90),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6316,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u113 Z2952 113),(R Z7036 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,Z5746,Z1280,Z1280⟩,⟨Z2327,(R Z6476 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R Z7188 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4926 u20 20) u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,Z6028,Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6668 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7338 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,Z5178,Z706,Z706⟩,⟨Z1871,(R Z6164 u118 118),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6823,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,(R (R Z7555 u88 88) u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3555,(R (R Z7625 u108 108) u118 118),Z35⟩,⟨(R u15 Z734 15),(R (R (R (R Z5230 u20 20) u26 26) u84 84) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1959 102),Z6207,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2826 63),Z6884,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1023,Z5503,Z1023,Z1023⟩,⟨Z2125,(R Z6370 u88 88),Z2125,Z2125⟩,⟨(R Z3013 u90 90),(R Z7088 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4776 u20 20) u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1389,Z5856,Z1389,Z1389⟩,⟨(R Z2371 u42 42),Z6579,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3191,(R Z7222 u108 108),Z3191,Z3191⟩⟩,⟨⟨Z593,(R (R Z4977 u26 26) u90 90),Z593,Z593⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6080,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6704 u118 118),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3317,Z7422,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R Z7678 u108 108),(R u65 Z69 65)⟩,⟨(R u79 Z757 79),(R (R Z5257 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2010,(R Z6228 u118 118),Z2010,Z2010⟩,⟨Z2871,(R Z6930 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u86 Z281 86),Z3810,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R Z5539 u26 26) u90 90),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2204,(R (R Z6396 u88 88) u118 118),Z2204,Z2204⟩,⟨Z3071,Z7114,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4820 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5960,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6612 u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3225 u118 118),(R Z7263 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5059 u20 20) u26 26) u84 84) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1656 u88 88),Z6106,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),(R Z6750 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,(R Z7501 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R Z7721 u118 118),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),(R (R Z5302 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6278,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2910 u88 88),Z6985,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1190,(R (R Z5585 u26 26) u90 90),Z1190,Z1190⟩,⟨(R (R Z2264 u36 36) u42 42),Z6439,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3106,(R Z7163 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u106 Z500 106),Z4891,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1479,Z6003,Z1479,Z1479⟩,⟨Z2477,Z6643,Z2477,Z2477⟩,⟨(R u127 Z3253 127),Z7300,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,(R (R Z5109 u26 26) u90 90),Z682,Z682⟩,⟨(R u100 Z1798 100),Z6144,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2678,(R Z6799 u88 88),Z2678,Z2678⟩,⟨Z3451,(R Z7521 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3706,Z7831,(R u100 Z182 100)⟩,⟨Z934,(R (R Z5428 u26 26) u90 90),Z934,Z934⟩,⟨(R u100 Z2074 100),Z6334,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u113 Z2958 113),Z7042,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z364,Z3882,Z364,Z364⟩,⟨(R (R Z1286 u81 81) u90 90),Z5750,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2338,(R Z6488 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3137 63),Z7199,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4933 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z6035,Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R Z6676 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7381 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z5187,Z712,Z712⟩,⟨(R (R Z1893 u33 33) u38 38),Z6176,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2744 113),(R Z6827 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3496,(R (R Z7562 u88 88) u118 118),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7573 u108 108),(R u1 Z8 1)⟩,⟨Z717,(R (R Z5214 u20 20) u84 84),Z717,Z717⟩,⟨(R u102 Z1900 102),Z6183,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2774 u38 38),Z6833,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3725,(R (R Z7848 u108 108) u118 118),(R u1 Z199 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z5442,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6347,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7066 u118 118),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z377,(R (R Z4734 u20 20) u84 84),Z377,Z377⟩,⟨Z1350,Z5826,Z1350,Z1350⟩,⟨Z2343,Z6520,Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R Z7206 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z569,Z4960,Z569,Z569⟩,⟨(R u86 Z1535 86),(R Z6046 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z6682 u108 108) u118 118),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3274 63),(R Z7399 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,Z7636,(R u1 Z40 1)⟩,⟨(R u79 Z745 79),(R (R Z5235 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z6214 u108 108),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6896 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R u86 Z1053 86),(R (R Z5510 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2172 106),(R (R Z6382 u88 88) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3037 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4783 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,Z5867,Z1400,Z1400⟩,⟨Z2377,Z6587,Z2377,Z2377⟩,⟨Z3199,Z7232,Z3199,Z3199⟩⟩,⟨⟨Z605,Z5030,Z605,Z605⟩,⟨Z1617,Z6088,Z1617,Z1617⟩,⟨Z2594,(R Z6712 u118 118),Z2594,Z2594⟩,⟨Z3324,(R Z7472 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7687 u118 118),(R u1 Z91 1)⟩,⟨(R u15 Z762 15),(R (R Z5266 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2027,(R Z6238 u88 88),Z2027,Z2027⟩,⟨Z2881,(R Z6953 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u102 Z288 102),Z3820,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1130,(R (R Z5564 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2229,Z6404,Z2229,Z2229⟩,⟨Z3086,(R Z7123 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z460,Z4848,Z460,Z460⟩,⟨(R (R Z1446 u84 84) u90 90),Z5968,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6620,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7273 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5068 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R Z6116 u88 88),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨(R u113 Z2636 113),Z6767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R (R Z7507 u88 88) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z7727,Z139⟩,⟨(R u79 Z794 79),(R (R Z5308 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z2061 100),Z6290,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u49 Z2926 49),Z7019,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1248,Z5726,Z1248,Z1248⟩,⟨Z2312,Z6450,Z2312,Z2312⟩,⟨(R Z3118 u108 108),Z7169,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4907 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,Z6015,Z1490,Z1490⟩,⟨(R Z2503 u108 108),Z6652,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7313 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z5143,Z694,Z694⟩,⟨(R u100 Z1851 100),(R Z6152 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2690 100),Z6807,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3460,(R (R Z7541 u88 88) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7587,(R u65 Z19 65)⟩,⟨Z721,(R (R Z5220 u20 20) u84 84),Z721,Z721⟩,⟨(R u102 Z1907 102),Z6190,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6837 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z961,Z5462,Z961,Z961⟩,⟨(R u106 Z2110 106),(R Z6353 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,Z7071,Z2992,Z2992⟩⟩,⟨⟨Z386,(R (R Z4754 u26 26) u90 90),Z386,Z386⟩,⟨Z1369,Z5830,Z1369,Z1369⟩,⟨Z2348,(R Z6526 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R (R Z7210 u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z578,(R (R Z4967 u26 26) u90 90),Z578,Z578⟩,⟨(R u86 Z1546 86),Z6056,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6688 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3294 127),(R (R Z7406 u88 88) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3591,Z7642,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u79 Z749 79),(R (R Z5243 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1980,Z6219,Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z6905,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3771,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1063,(R (R Z5520 u26 26) u90 90),Z1063,Z1063⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6387 u88 88),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3051 127),Z7106,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4808,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5890,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u102 Z2382 102),(R Z6595 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3209,Z7237,Z3209,Z3209⟩⟩,⟨⟨(R Z614 u108 108),Z5044,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1630,(R Z6095 u118 118),Z1630,Z1630⟩,⟨(R u49 Z2598 49),Z6724,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R Z7489 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,Z7706,(R u1 Z102 1)⟩,⟨(R u15 Z766 15),(R (R Z5288 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2038,Z6246,Z2038,Z2038⟩,⟨Z2885,(R (R Z6957 u88 88) u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3829,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1154,(R (R Z5574 u26 26) u90 90),Z1154,Z1154⟩,⟨(R Z2240 u108 108),Z6424,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,(R Z7143 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4855,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1455,Z5980,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6631,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z7277,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5072 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6123,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2658,Z6781,Z2658,Z2658⟩,⟨Z3412,(R Z7511 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3688,(R Z7732 u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R Z5312 u20 20) u84 84),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z2066,Z6298,Z2066,Z2066⟩,⟨(R u113 Z2943 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5740,Z1273,Z1273⟩,⟨Z2318,Z6468,Z2318,Z2318⟩,⟨(R Z3122 u108 108),Z7181,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4918,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1496,(R Z6022 u118 118),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6660,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R Z7319 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z702,Z5147,Z702,Z702⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6160,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u49 Z2705 49),Z6820,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3465,(R Z7549 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7616 u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z727 15),(R (R (R (R Z5224 u20 20) u26 26) u84 84) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1923 u97 97),Z6203,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2814 63),(R (R Z6876 u108 108) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3745,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5496,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u106 Z2116 106),(R Z6358 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3003 106),(R Z7082 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z397,(R (R (R (R Z4770 u20 20) u26 26) u84 84) u90 90),Z397,Z397⟩,⟨Z1381,Z5853,Z1381,Z1381⟩,⟨Z2364,Z6572,Z2364,Z2364⟩,⟨Z3182,(R Z7214 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z585,(R (R Z4974 u26 26) u90 90),Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6072,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6700,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),(R Z7410 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7670,(R u65 Z64 65)⟩,⟨(R u79 Z753 79),(R (R Z5253 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2003,Z6224,Z2003,Z2003⟩,⟨Z2860,(R Z6915 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3794,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),(R (R Z5531 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2191,(R (R Z6393 u88 88) u118 118),Z2191,Z2191⟩,⟨(R u127 Z3062 127),Z7111,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4814 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1427,Z5942,Z1427,Z1427⟩,⟨(R u106 Z2386 106),Z6603,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3219,(R Z7246 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z619 15),Z5051,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1653 u88 88),Z6102,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),Z6737,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3355,(R Z7498 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R Z7716 u118 118),(R u65 Z116 65)⟩,⟨(R u79 Z786 79),(R (R Z5299 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6268,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6970,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),(R (R Z5580 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2252,Z6434,Z2252,Z2252⟩,⟨Z3097,Z7157,Z3097,Z3097⟩⟩,⟨⟨(R u106 Z492 106),Z4878,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1470,Z5995,Z1470,Z1470⟩,⟨Z2454,(R Z6636 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7291,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R (R Z5103 u26 26) u90 90),Z671,Z671⟩,⟨(R Z1791 u33 33),Z6136,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6793 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3432,(R Z7518 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3699,(R (R Z7825 u108 108) u118 118),(R u100 Z174 100)⟩,⟨(R u86 Z909 86),(R (R Z5423 u26 26) u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u102 Z2071 102),Z6324,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2953 113),Z7037,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z3879,Z349,Z349⟩,⟨(R (R Z1282 u81 81) u90 90),Z5747,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2328,Z6480,Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z7194,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4929 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,Z6031,Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6672,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z7350,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z707,Z5179,Z707,Z707⟩,⟨Z1885,Z6170,Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6824 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3491,(R (R Z7558 u88 88) u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3559,(R Z7626 u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z741 15),(R (R (R (R Z5231 u20 20) u26 26) u84 84) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1965 102),Z6208,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2829,(R Z6887 u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5504,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2128,(R Z6372 u88 88),Z2128,Z2128⟩,⟨(R u63 Z3019 63),(R Z7089 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4778 u20 20) u84 84),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1390,Z5857,Z1390,Z1390⟩,⟨(R (R Z2373 u38 38) u42 42),Z6580,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3194,Z7226,Z3194,Z3194⟩⟩,⟨⟨Z594,(R (R Z4978 u26 26) u90 90),Z594,Z594⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6082 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6707,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z7429 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3617,(R Z7679 u108 108),(R Z87 u98 98)⟩,⟨Z758,(R (R Z5260 u20 20) u84 84),Z758,Z758⟩,⟨Z2016,Z6230,Z2016,Z2016⟩,⟨Z2872,(R Z6946 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u102 Z282 102),Z3811,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5540 u26 26) u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2205,(R Z6398 u88 88),Z2205,Z2205⟩,⟨Z3079,Z7115,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4821 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5962,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6615,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3226,Z7265,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5060 u20 20) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1657 u88 88),Z6107,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),Z6752,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,(R Z7503 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R Z7723 u108 108),(R u65 Z127 65)⟩,⟨(R u79 Z790 79),(R (R Z5303 u20 20) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6280,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6987 u108 108),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3858,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1191,Z5639,Z1191,Z1191⟩,⟨(R (R Z2266 u36 36) u42 42),Z6440,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3108,(R Z7164 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z503 106),Z4899,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1480,Z6007,Z1480,Z1480⟩,⟨Z2478,Z6644,Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R Z7305 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R (R Z5111 u26 26) u90 90),Z688,Z688⟩,⟨(R u100 Z1799 100),Z6147,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2679 100),(R (R Z6801 u88 88) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3452,(R Z7535 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3716,(R Z7832 u118 118),(R u100 Z185 100)⟩,⟨Z935,(R (R Z5430 u26 26) u90 90),Z935,Z935⟩,⟨Z2083,Z6336,Z2083,Z2083⟩,⟨Z2961,Z7046,Z2961,Z2961⟩⟩,⟨⟨Z365,Z3883,Z365,Z365⟩,⟨(R Z1287 u81 81),Z5751,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2339,Z6492,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R Z7200 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4934 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1528 86),Z6036,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),(R Z6678 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z7390 u108 108) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z713,Z5191,Z713,Z713⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6178 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),Z6828,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3498,(R Z7563 u88 88),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31746 ok31746)
