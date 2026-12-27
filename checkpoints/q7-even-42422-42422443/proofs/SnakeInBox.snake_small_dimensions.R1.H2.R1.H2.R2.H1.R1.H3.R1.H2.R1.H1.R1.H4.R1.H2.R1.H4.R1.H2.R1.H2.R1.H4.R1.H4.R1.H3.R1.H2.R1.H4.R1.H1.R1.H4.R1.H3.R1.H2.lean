import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s31129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 7231970447087142141994) (lf 57349)) (node (lf 10805780625) (lf 119856968712216) (lf 10805780625) (lf 10805780625)) (node (lf 7449731147) (lf 113262180548666) (lf 7449731147) (lf 7449731147)) (node (lf 16577896691) (lf 129755190755384) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957888523) (lf 3219847) (lf 1062952873401057340) (lf 24740957888523)) (node (lf 92484965266054652776169490) (lf 8043681221830785957916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12617996332616565440534) (lf 131955220676686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615707) (lf 134153237332072) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657363) (lf 1134986279256424464) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 13422362668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 122608834625544) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 120953259130888) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 85772107743256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 119858847760436) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 1098959680724262932) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 6936777493816350752788) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3359067) (lf 882803390479368242) (lf 1204363)) (node (lf 10847144912192639614982) (lf 9150593950447406153752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7584096335) (lf 8043681241621995257920) (lf 7584096335) (lf 7584096335)) (node (lf 13724936101522781798452) (lf 1062972120223285308) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301723147) (lf 981870486713819164) (lf 9003074078436385194076) (lf 5301723147)) (node (lf 1089973376620322962) (lf 8043744272225569259548) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15101255833) (lf 138554572243056) (lf 15101255833) (lf 15101255833)) (node (lf 68727732084845) (lf 1062926485121237000) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 9297978747454954586128) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 1135026961187029036) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 860268902083624972) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 990868890009780236) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572181645) (lf 1080947480969183256) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495621) (lf 7379562420672666271798) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 12818645030) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440941) (lf 8117414150532183326740) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 103361072824376) (lf 1543577607)) (node (lf 128655344099466) (lf 1134992876326191132) (lf 128655344099466) (lf 128655344099466)) (node (lf 12470404365078690807826) (lf 8043744292016778559552) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443547829) (lf 1062972120760156228) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140957193) (lf 5756068777307456864272) (lf 1140957193) (lf 1140957193)) (node (lf 134702859460787) (lf 837768490630152236) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626206978123) (lf 9150593986731289870426) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719085) (lf 891806189405683720) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 8043681215233716191248) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 109962840309806) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 1004423672578670604) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 909804095509299212) (lf 3285391) (lf 3285391))) (node (node (lf 516111) (lf 9150395792063801491480) (lf 516111) (lf 516111)) (node (lf 8486466154191170060422) (lf 117659958689846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 105014769811498) (lf 7584211023) (lf 7584211023)) (node (lf 3506487) (lf 846770192460890150) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 129749620686904) (lf 2885787659)) (node (lf 16040452239) (lf 102265050841116) (lf 16040452239) (lf 16040452239)) (node (lf 16443400389) (lf 138551887888456) (lf 16443400389) (lf 16443400389)) (node (lf 16577650871) (lf 1004423677276291154) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 900822184887795756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725987057755) (lf 12818645087) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 891816085010481160) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 8855401004873196158992) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 100067638165556) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 860290892853379092) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 990868890815528972) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 7379562404179991855128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 9150593966940080570422) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211053) (lf 1098983324385181746) (lf 7584211053) (lf 7584211053)) (node (lf 3547567) (lf 1098981670956531750) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548869) (lf 3260753) (lf 882798992432857130) (lf 548869)) (node (lf 15100813457) (lf 138548666662936) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 138550948364346) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 134155384815672) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 891820485338775620) (lf 9887652990688889487364)) (node (lf 102816619602099) (lf 9298059818845317169180) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134471) (lf 123159664394326) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 1099008059235991647) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925139) (lf 9297942718657935556624) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393267) (lf 1117002666804314156) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 115455096930312) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 666609713215078412) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 9150287705672744402968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 138550545711156) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 105015306240038) (lf 7449960523) (lf 7449960523)) (node (lf 3473695) (lf 846758097833099284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 8707809056576439468082) (lf 1409359877)) (node (lf 58827026571307) (lf 9298275989428408090648) (lf 58827026571307) (lf 58827026571307)) (node (lf 6510157841) (lf 9298059838636526469184) (lf 6510157841) (lf 6510157841)) (node (lf 136905641320629) (lf 909834883244310596) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956871) (lf 837769590745808950) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 9298140883638609985564) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040033) (lf 9150566958536455831630) (lf 2040033) (lf 2040033)) (node (lf 68727329366109) (lf 882786895388639240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 8855274904083629555728) (lf 5838659603) (lf 5838659603)) (node (lf 33539064438813) (lf 1117024657037197356) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 1004400582834143244) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 765688906225369100) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 6862972505321892069400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768226848834) (lf 8043645207327418089526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792429613) (lf 134153237332006) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408175) (lf 882786897804951572) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 107759119401016) (lf 4764917767)) (node (lf 59926403964941) (lf 6862999529118679597084) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 8855446067257749012544) (lf 16309215443) (lf 16309215443)) (node (lf 8121147447) (lf 1004418178912763974) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 7084234350616960499728) (lf 87970662170764) (lf 87970662170764)) (node (lf 12685058197) (lf 1135006070465789996) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608357357895706) (lf 9150666047623862812768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 882803388063301640) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598996) (lf 117657408552976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399665309) (lf 113261375242286) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852597349) (lf 1062954524816015372) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1098955282677432332) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 100065759117336) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 138550679928886) (lf 57729259987013) (lf 57729259987013)) (node (lf 110620845065368920025317422) (lf 105015306289202) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391803) (lf 1098976173398310950) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033517067) (lf 3178869) (lf 7748515319844572790844) (lf 5033517067)) (node (lf 1433745) (lf 9150422815860589019164) (lf 1433745) (lf 1433745)) (node (lf 2007261) (lf 9298086864632337252424) (lf 2007261) (lf 2007261)) (node (lf 70926621122665) (lf 1062964973599031378) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 8264843985735028801552) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 1080966172666970156) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846489067610) (lf 122605478772744) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 974943) (lf 1062952873400696840) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 9298140877041540218896) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 9150404814656219037748) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 9003074034455920082956) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 8265006119719660945432) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 9298276005921082507318) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 122608163455032) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 129749620686886) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 846774590507515954) (lf 155659)) (node (lf 352291) (lf 9298086838244058185752) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 9150566947541339553850) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 1004411581171810364) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 3408255) (lf 1062957271447568452) (lf 702640716170477700)) (node (lf 133603213615283) (lf 123155772080156) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 123159932829786) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 765688905285599240) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010609527555859234970) (lf 14630469676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 6980100104) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 7231790286609372577804) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 819738698689380376) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 9298140896832749518900) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 105015977410598) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 945837291111645204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1062947375842918450) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 864776894657429532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513262256589701136) (lf 123158187999296) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 139104933028069) (lf 1004418178778546244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 13825064995) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 9150666010240467468316) (lf 33538930286613) (lf 33538930286613)) (node (lf 2039961) (lf 9150666037728258162766) (lf 2039961) (lf 2039961)) (node (lf 114852675792889672658419772) (lf 1098959680723648520) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282175639) (lf 7600923328666862616592) (lf 12282175639) (lf 12282175639)) (node (lf 35738221977629) (lf 7084369475098456277038) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 1004406080392364044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 801717703244398604) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615890572) (lf 9150368770466037219352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113812943986823) (lf 9298023804341949300790) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091627) (lf 122606955462698) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195187) (lf 9002920916466635718676) (lf 3195187) (lf 3195187)))) (node (node (node (lf 108861718642823) (lf 3309929) (lf 108858631045176) (lf 108861718642823)) (node (lf 11068532865973856059404) (lf 9297969746852769595420) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120410953375891) (lf 9298239982621621616704) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 1062972120894373958) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 8264825971336519286800) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 12214255660) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 122604942254092) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131228) (lf 103358120001544) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87971199107220) (lf 136349106503696) (lf 87971199107220) (lf 87971199107220)) (node (lf 139101174472885) (lf 136351119769646) (lf 139101174472885) (lf 139101174472885)) (node (lf 7852564549) (lf 1099000914021089292) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 8707709956493916209164) (lf 3260681) (lf 3260681))) (node (node (lf 1269903) (lf 8855256894083166552088) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 9298086854736732602422) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 1004410480989077554) (lf 16040943823) (lf 16040943823)) (node (lf 3522875) (lf 6979780646) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624254603) (lf 3375481) (lf 8117459208518689669180) (lf 13624254603)) (node (lf 1581201) (lf 7600923335263932383260) (lf 1581201) (lf 1581201)) (node (lf 2007189) (lf 8855419050058031251528) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259515448) (lf 1099000918718709842) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944596496389) (lf 783705503087034384) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542169) (lf 12885426220) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305051) (lf 105015306240008) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 107759119400968) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069845) (lf 9150666003643397701648) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 990873288258060308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424537) (lf 1062930883167961108) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 109961363914776) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 8265006138411358617658) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 111063492804664) (lf 1990771) (lf 1990771)) (node (lf 3211591) (lf 9002812842170206535722) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1098976173398360114) (lf 1138821)) (node (lf 1876101) (lf 8855419023669752184856) (lf 1876101) (lf 1876101)) (node (lf 8781650092016033906830) (lf 9298239979323086733370) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 1004423675799896124) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771370446980) (lf 684626310546522128) (lf 1062958370959196230) (lf 85771370446980)) (node (lf 837769598330101906) (lf 7896134290838605381660) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 2040023) (lf 131956428636256) (lf 2040023) (lf 2040023)) (node (lf 16846250171) (lf 882782497342062600) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 9297969740255699828752) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 16912449580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 129757338238984) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 8707529812508821061644) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 10200907800) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940559313576148996) (lf 7084387493895012302902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 122608834625574) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 1098959680723943444) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1220741) (lf 3490145) (lf 891816085010481208) (lf 1220741)) (node (lf 129205167022219) (lf 981870486713892892) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 8265069192104676802624) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 107759119622212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 16912449571) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363464596172608782356) (lf 900815587817930796) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1117015867253129368) (lf 9150566962934502342742) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105067245757) (lf 129749620146184) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 9150449830861283524624) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 7084387489496965791790) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9002812825677532119052) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 7379508360984463310872) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 8855337975369133785142) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957302051044) (lf 1004411579963850794) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391797) (lf 1062930883168501780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143286557491204) (lf 3244397) (lf 115455700910136) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 9150404801462079504412) (lf 61026049777679) (lf 61026049777679)) (node (lf 2007251) (lf 119860189937736) (lf 2007251) (lf 2007251)) (node (lf 16577880279) (lf 122609103339594) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 6641530507245635469328) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1080963973643681836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 107764958093380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 6979780616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107389979) (lf 8855364976076177129488) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730676) (lf 9150666020136072118318) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16443547845) (lf 1004396185324437524) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 882782499758440460) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 102264782405656) (lf 1564823) (lf 1564823)) (node (lf 7047028745) (lf 8855419040162426601526) (lf 7047028745) (lf 7047028745)) (node (lf 16040714415) (lf 122607492726834) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 945859281344233510) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624369291) (lf 3473785) (lf 8707809062073997606972) (lf 13624369291)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 9298239987019668127816) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130805) (lf 1099000919389798492) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836931263069331474) (lf 9664036880) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11511308765289750364184) (lf 1008911876090232876) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14832853149) (lf 107764957872136) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 108858631045128) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 6641530511643681980440) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 109963242962996) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040712) (lf 122605479460884) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391773) (lf 6936741465019331723284) (lf 3391773) (lf 3391773))) (node (node (lf 10805813401) (lf 9150485864056349065240) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173196812426) (lf 109963645616186) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 120952655151160) (lf 8255332435) (lf 8255332435)) (node (lf 3162443) (lf 990885382684344362) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 8117414162626811232298) (lf 90117)) (node (lf 12953329817) (lf 123155503644696) (lf 12953329817) (lf 12953329817)) (node (lf 5302214671) (lf 123157785346106) (lf 5302214671) (lf 5302214671)) (node (lf 16846332147) (lf 129757338239032) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 3375485) (lf 1098981670956892220) (lf 24740957921293)) (node (lf 92487031319406406334308386) (lf 8265042150715703230492) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248672278) (lf 136353267253326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 134148204068959) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190675) (lf 95667175669776) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550600218) (lf 927851479636181036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 111063492804616) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 129749620686856) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 8043483061248158040088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 1099000914557960212) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 801722104512135188) (lf 3359007) (lf 3359007)))) (node (node (node (lf 873778601320824964) (lf 3440987) (lf 8707746006181656166450) (lf 873778601320824964)) (node (lf 1400875) (lf 9298167903037351002136) (lf 1400875) (lf 1400875)) (node (lf 6510206993) (lf 8265042170506912530496) (lf 6510206993) (lf 6510206993)) (node (lf 13724936103172250566708) (lf 1099000917242314812) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301723143) (lf 100060054863916) (lf 1099008059235991656) (lf 5301723143)) (node (lf 1482805) (lf 8265123215508996046876) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 138555109113976) (lf 16711868617) (lf 16711868617)) (node (lf 68727732084829) (lf 1098955282677071880) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691192343) (lf 7084387473004291375120) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 1080987063388209196) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 76972793577484) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 1116976278525018136) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026930679425286276) (lf 105565330604086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 14966128678) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 846758100785922068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 1062952873400696888) (lf 2617319431)) (node (lf 1053944579064422538) (lf 7379481341585722294300) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12470512451469747699730) (lf 8265123235300205346880) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 1098986074036666436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 684626311150501904) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12148170901) (lf 864790088797028396) (lf 12148170901) (lf 12148170901)) (node (lf 51133398212635) (lf 9298167939321234718810) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719037) (lf 93465468026888) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13745439023113) (lf 9150485859658302554128) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557187765) (lf 8043681231726390607918) (lf 106115557187765) (lf 106115557187765)) (node (lf 1089999768121016514) (lf 105012756545548) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293443) (lf 990868890009927692) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 6863008534118911098904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 123157516910646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 122606955855914) (lf 7584210991) (lf 7584210991)) (node (lf 3522871) (lf 97860293378086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 134148204068920) (lf 5033271307)) (node (lf 131403384971407) (lf 7600896313666168111132) (lf 131403384971407) (lf 131403384971407)) (node (lf 14161584277) (lf 7896134315027861192776) (lf 14161584277) (lf 14161584277)) (node (lf 9150697582724241866934) (lf 115461539561554) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 7600761199080276983824) (lf 14161207443) (lf 14161207443)) (node (lf 135252682399894) (lf 12482723884) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332555816989) (lf 105012755791880) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 945859281344233480) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 9150548910053085855760) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 7600878312461798129716) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 1004406080929234964) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 8707854071681992327180) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 9298167919530025418806) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211049) (lf 1098976173398679602) (lf 7584211049) (lf 7584211049)) (node (lf 3178821) (lf 107759119400998) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3293521) (lf 891806191687614506) (lf 90119)) (node (lf 15101075617) (lf 8265069170114444247064) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 8043708259921224646714) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 882810542942093372) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 8707755023276515573828) (lf 9887652997285959254020)) (node (lf 100617462112403) (lf 113260167282716) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134423) (lf 131955757547606) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 1099008066416705644) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657349) (lf 6715425569931664982032) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399583387) (lf 1135017065582231596) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 122609640030216) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 6567707499954620760076) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 9297861658262689251352) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 8265069185507607035956) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 122607492284454) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 882786895388934164) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 9002956961756329164850) (lf 4630585349)) (node (lf 58827831894059) (lf 810733698323677212) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583899665) (lf 113262583201856) (lf 7583899665) (lf 7583899665)) (node (lf 16980549875) (lf 1004413780731969604) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745239183) (lf 1008911876090257472) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834773) (lf 8855446047466539712540) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843353) (lf 8855446074954330406990) (lf 1843353) (lf 1843353)) (node (lf 68727329366077) (lf 990873288056143880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 9297996761853464100880) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 1135039055815114796) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 105012756152332) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 7231889365801174908940) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939732) (lf 7084333434206809341976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 8265006136212335362102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 134148203995174) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 8707745989688981749780) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 1062957271447273528) (lf 4765048839)) (node (lf 59927477723149) (lf 7084360458003596869660) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 7986896951) (lf 108858631249990) (lf 7986896951) (lf 7986896951))) (node (node (lf 1204243) (lf 83572547584016) (lf 1204243) (lf 1204243)) (node (lf 16443220149) (lf 837769590141796396) (lf 16443220149) (lf 16443220149)) (node (lf 104576584825607806998102042) (lf 9298240000213807661152) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527037) (lf 97863514603528) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345598984) (lf 119856431841296) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100906021045) (lf 119858445107246) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258181) (lf 1062972117002059788) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 7231970430594467725324) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 7600878297068635340824) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 8265069186607118663734) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 122607492333618) (lf 16175194347) (lf 16175194347)) (node (lf 3440955) (lf 103358120001574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597722763) (lf 3277173) (lf 882808888037507132) (lf 9597722763)) (node (lf 1974447) (lf 9297996768450533867548) (lf 1974447) (lf 1974447)) (node (lf 1810581) (lf 8043744296414825070664) (lf 1810581) (lf 1810581)) (node (lf 66528306077753) (lf 1062964968028889170) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 8855139796094808195088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1116994970222805036) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567305453124927516) (lf 12818104328) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 909407) (lf 1098981670956531720) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 8855446040869469945872) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 9297996781644673400884) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1004413777510744084) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 81367618863124) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 8855301930079440338968) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 7379562422871689527354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 107764957872184) (lf 16175194349) (lf 16175194349)) (node (lf 3293509) (lf 1099008059235991590) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3227987) (lf 945853783786061874) (lf 286739)) (node (lf 417827) (lf 8043744270026546003992) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 9298140900131284402234) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 1004413780195098684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 3441023) (lf 1098986069003403332) (lf 702640716170477700)) (node (lf 133602810945683) (lf 131951865233436) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 801717702841434120) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876933) (lf 7600869285471334072336) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029098) (lf 15033172012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 14966128648) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 7748299120674179547148) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230797) (lf 837753097467297816) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 122608163455014) (lf 15906726091) (lf 15906726091)) (node (lf 3260711) (lf 990873288056438804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 1098976173398753330) (lf 10000375941)) (node (lf 102816082649227) (lf 900805692213264412) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271052682723344) (lf 131954281152576) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16980582645) (lf 990899676537126980) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 15033172003) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 9298239962830412316700) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950537) (lf 9298239990318203011150) (lf 16711950537) (lf 16711950537)) (node (lf 114852675792889672658288700) (lf 3758407688) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429659287) (lf 7896071233846752313360) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 7379517380278345973806) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 882810539720867852) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 6936777489418304241676) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 6715425574329711493144) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 109963377180726) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 882810541734133802) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277107) (lf 9002956945263654748180) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40133852274697) (lf 3342697) (lf 990902974870536248) (lf 40133852274697)) (node (lf 1351139265865949196) (lf 7084369465202851627036) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8929206034056095482002) (lf 9298276011418640646208) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1004418179181199434) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 8855121781696298680336) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 963870381587218476) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 122605479125012) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345131196) (lf 107756703383560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 138550143057966) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 105013292875796) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 9002857861673805905932) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 9150404799263056248856) (lf 1564827) (lf 1564827)) (node (lf 7047028805) (lf 8043744286519220420662) (lf 7047028805) (lf 7047028805)) (node (lf 16040943791) (lf 1004413779524010034) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 129749620293670) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 891816087292264508) (lf 11476787339)) (node (lf 1974465) (lf 8043645193033766928412) (lf 1974465) (lf 1974465)) (node (lf 16443482309) (lf 9298140907827865796680) (lf 16443482309) (lf 16443482309)) (node (lf 13872496543863466164280) (lf 120953259155548) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139004497941) (lf 819734300642869264) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 927847081589604396) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 122607492284424) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 1062957271447273480) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069837) (lf 9298239956233342550032) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806208975238779568160) (lf 8855301945472603127860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642313) (lf 1004423673115541524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 1098959680723795988) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 7600959361861928157208) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 8855301948771138011194) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986913395) (lf 122609103093816) (lf 7986913395) (lf 7986913395)) (node (lf 3227975) (lf 846770192461004842) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 8117414167024857743410) (lf 1204357)) (node (lf 15302295684) (lf 9150566928849641881624) (lf 15302295684) (lf 15302295684)) (node (lf 6510207049) (lf 9298276008120105762874) (lf 6510207049) (lf 6510207049)) (node (lf 112434676557187077582389300) (lf 105015977771068) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85771571798148) (lf 684626312694005776) (lf 1098987168515031110) (lf 85771571798148)) (node (lf 1089973376620331187) (lf 8043708243428550230044) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1761433) (lf 136354475212896) (lf 1761433) (lf 1761433)) (node (lf 16846119099) (lf 891789696731021320) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147990677) (lf 7084369458605781860368) (lf 12147990677) (lf 12147990677)) (node (lf 1548349) (lf 1008919572671741996) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 134153237331976) (lf 8657838173) (lf 8657838173)) (node (lf 8658034753) (lf 9002677717688710758412) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638221) (lf 927825091356885016) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940559313576148996) (lf 8043618185729653817398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 122609103093798) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 7231970434992514236436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3514795) (lf 909830483788398648) (lf 1613957)) (node (lf 102266259726474) (lf 1008892084880769052) (lf 102266259726474) (lf 102266259726474)) (node (lf 50033618214931) (lf 8855365002464456196160) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114357) (lf 122608700686404) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1008901980485435436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 9298140915524447191126) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 93462246801416) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642887) (lf 9298023783451228373008) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 8855274920576303972398) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 846753699786588172) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 98966247473176) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 9150485880549023481910) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554573168874) (lf 945860936517435434) (lf 138554573168874) (lf 138554573168874)) (node (lf 3424565) (lf 1098959680724336660) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277830) (lf 3342701) (lf 120953259130936) (lf 9740205143287027277830)) (node (lf 11142328850567594852366) (lf 9297978754052024352796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728661) (lf 123158724870216) (lf 1728661) (lf 1728661)) (node (lf 16577880247) (lf 1062972121162809418) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 6715317483540607893520) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1116992771199516716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 122609103093823) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872510601273245884) (lf 129749620293640) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 9150512881256066826256) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 9298239972726016966702) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2007269) (lf 1004400583371014164) (lf 2007269) (lf 2007269)) (node (lf 3260685) (lf 8707745985290935238668) (lf 3260685) (lf 3260685))) (node (node (lf 1826967) (lf 8264979098121896673304) (lf 1826967) (lf 1826967)) (node (lf 13490512069) (lf 9150566945342316298294) (lf 13490512069) (lf 13490512069)) (node (lf 8855513644349823500462) (lf 1062954527366152242) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 990895278289027110) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624500363) (lf 3506553) (lf 990895279094595644) (lf 13624500363)) (node (lf 32439284441139) (lf 9298023790048298139676) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 117661569302606) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018101) (lf 129755190755432) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182836929063844724740) (lf 927820693310373904) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 1080969471201902636) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 107758515421192) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1062958370958917640) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 6715317487938654404632) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 9298059832039456702516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004680) (lf 1062954525352886292) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440925) (lf 765693307493105684) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 9298059816646293913624) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 8043681238323460374586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 122610311200824) (lf 8255332403) (lf 8255332403)) (node (lf 3195211) (lf 93465468141610) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 9002857878166480322602) (lf 155653)) (node (lf 15100813465) (lf 131951596797976) (lf 15100813465) (lf 15100813465)) (node (lf 7449731143) (lf 131953878499386) (lf 7449731143) (lf 7449731143)) (node (lf 16443662547) (lf 134153237332024) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 9003074060844199149628) (lf 80999653353768227677749252)) (node (lf 92487031301390908245950482) (lf 8855337961075482624028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 138552290541646) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332443) (lf 134155384815720) (lf 8255332443) (lf 8255332443))) (node (node (lf 99516339626131) (lf 8264925050528321617936) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399648939) (lf 981894675969933356) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 122609103093768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 134148204068872) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 8264843990133075312664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 105014769303590) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 8707664924895688933396) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3490139) (lf 9002893911361545863218) (lf 1089541)) (node (lf 32438747504683) (lf 9150666008041444212760) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583948817) (lf 8855337980866691924032) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028083) (lf 891820484734795844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 1080959575597105187) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 8855419025868775440412) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430052505) (lf 8265105228598277226574) (lf 14430052505) (lf 14430052505)) (node (lf 70926889558125) (lf 81367618715656) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 102264245534736) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 1117015860944044076) (lf 33539064504365) (lf 33539064504365)) (node (lf 942181) (lf 105012756004876) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 1062926485121449996) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730829) (lf 1134990677302935576) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 7600923349557583544374) (lf 1630279) (lf 1630279)) (node (lf 62129722712109) (lf 129755190755366) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506477) (lf 8707709960891962720276) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 1098981670956531768) (lf 4764803079)) (node (lf 33538124898317) (lf 95667980976156) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512453668770955282) (lf 8855419045659984740416) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 1098986069003329604) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 6641512492847125954576) (lf 9731956877) (lf 9731956877)) (node (lf 16443154611) (lf 900818886352863276) (lf 16443154611) (lf 16443154611)) (node (lf 67626072694811) (lf 9298239996915272777818) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224653533) (lf 97860293378056) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31338296188949) (lf 9298059812248247402512) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115557187741) (lf 8265042160611307880494) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 76972794044428) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 76972793724940) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 7084369463003828371480) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 1062972119015325738) (lf 7449927727) (lf 7449927727)) (node (lf 3178809) (lf 846774590507466790) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2885804043) (lf 3539313) (lf 1099008059235991608) (lf 2885804043)) (node (lf 1071961176664260750) (lf 8264979100320919928860) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400341) (lf 8043708267617806041160) (lf 16443400341) (lf 16443400341)) (node (lf 2039929) (lf 115455701016658) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 7895909104260166680592) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 927843783054671916) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 122604941836296) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 990895278289027080) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 9298122862643030704144) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 8264961099116549947444) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 882810540257738772) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 1062926485121990668) (lf 3195157) (lf 3195157))) (node (node (lf 2214830105) (lf 7600923333064909127704) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 9150666024534118629430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 1099000916571226162) (lf 7584194665) (lf 7584194665)) (node (lf 3195205) (lf 1062957271447273510) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 1098971775352242218) (lf 155655)) (node (lf 8265006124671490523280) (lf 8855364980474223640600) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 113813078204559) (lf 8043744288718243676218) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 882808887433527356) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 3359103) (lf 9002902928456405270596) (lf 86321394720907)) (node (lf 133602945179827) (lf 117658213859356) (lf 133602945179827) (lf 133602945179827)) (node (lf 16577650887) (lf 136353804124246) (lf 16577650887) (lf 16577650887)) (node (lf 16980599019) (lf 666609712007053320) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339658901) (lf 7084360451406527102992) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393259) (lf 13825065004) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 122610311200776) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 666609714423037964) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 783709901133545496) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 8855364995867386429492) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 12818251814) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 891794094777892884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 8707854092572713254962) (lf 1409392645)) (node (lf 58827026554891) (lf 819740897712635932) (lf 58827026554891) (lf 58827026554891)) (node (lf 7584096273) (lf 117660629778496) (lf 7584096273) (lf 7584096273)) (node (lf 139104664576181) (lf 945863686705791044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892722831) (lf 13423370312) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 9150593952646429409308) (lf 64325524299827) (lf 64325524299827)) (node (lf 2040009) (lf 9150593980134220103758) (lf 2040009) (lf 2040009)) (node (lf 68727329235005) (lf 81370839941128) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893331) (lf 7379562399781945344016) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 1135043453861691436) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 122604942196748) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 765688909446594572) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615939724) (lf 95667712540696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393167559) (lf 8855301946572114755638) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429734148749317144620) (lf 134155384815654) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457327) (lf 9002893894868871446548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 1098986069003108408) (lf 13355835527)) (node (lf 1351112876580225036) (lf 98966515908636) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16309248211) (lf 9298167925027583557696) (lf 16309248211) (lf 16309248211)) (node (lf 7986798647) (lf 122608834904134) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 7600743184681767469072) (lf 1543675923) (lf 1543675923)) (node (lf 16443154581) (lf 864791188308672556) (lf 16443154581) (lf 16443154581)) (node (lf 121510733439179) (lf 9298276029010826690656) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 1062947375842476040) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893333) (lf 123154966773776) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021021) (lf 123156980039726) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8117414146134136815628) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 8043600154838469885976) (lf 1826977) (lf 1826977)) (node (lf 7047028807) (lf 8855364996966898057270) (lf 7047028807) (lf 7047028807)) (node (lf 16175194343) (lf 1004406082942500914) (lf 16175194343) (lf 16175194343)) (node (lf 3473723) (lf 107756703383590) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10403029131) (lf 3309941) (lf 8707746011679214305340) (lf 10403029131)) (node (lf 16174817455) (lf 7379562406379015110684) (lf 16174817455) (lf 16174817455)) (node (lf 2007237) (lf 8265105225299742343240) (lf 2007237) (lf 2007237)) (node (lf 70926621024313) (lf 1062972121699680338) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1220629) (lf 9150287701274697891856) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1135009369000722476) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 14965587976) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 115457138689183988937637950) (lf 891820483057057800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 9150593946049359642640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 7379562419573154644020) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 945860935041040404) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 846758097832951828) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 9150449835259330035736) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 105565599039546) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 122608700391480) (lf 17248952557) (lf 17248952557)) (node (lf 3342661) (lf 801734195918815274) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 97863514652722) (lf 77978150488493595035746308)) (node (lf 1482885) (lf 9150548914451132366872) (lf 1482885) (lf 1482885)) (node (lf 1071978770998050958) (lf 8855446063959214129210) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 945860937725395004) (lf 2007157) (lf 2007157))) (node (node (lf 79174300680324) (lf 3506559) (lf 9003074065242245660740) (lf 79174300680324)) (node (lf 102816619585683) (lf 136349911810076) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843415) (lf 136354072559706) (lf 1843415) (lf 1843415)) (node (lf 16846315707) (lf 76969572139016) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147957909) (lf 8264952072126085890064) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029082) (lf 16107044908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 129755190755336) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 8117234002149041668108) (lf 8658067521) (lf 8658067521))) (node (node (lf 88521223348365) (lf 864774695634173976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259681833026) (lf 9298167918430513791028) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15906726059) (lf 107758515421222) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 81370840236052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3408225) (lf 9003074055346641010738) (lf 1155205)) (node (lf 129205167055019) (lf 10469343260) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716473472877395984) (lf 136352327729216) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 139104933028021) (lf 1004423676336767044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706439) (lf 15033983072) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 9298275991627431346204) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101141145) (lf 8265123247394833252438) (lf 15101141145) (lf 15101141145)) (node (lf 114852675792889672121417788) (lf 103358119854088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 8265006115321614434320) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 8855256906177794457646) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 882782499154460684) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 801717706465624076) (lf 17248821441) (lf 17248821441))) (node (node (lf 270359) (lf 6862999526919656341528) (lf 270359) (lf 270359)) (node (lf 118210990497927) (lf 7600959378354602573878) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399416036) (lf 882798991828877354) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309875) (lf 8707854076080038838292) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 111057654333496) (lf 9739988966106397196292)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 1810643) (lf 113263120072776) (lf 1810643) (lf 1810643)) (node (lf 16712130775) (lf 1004423676739420234) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 9150269686876188377104) (lf 5570256915) (lf 5570256915)) (node (lf 65424767508531) (lf 981884780365135916) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 14965792806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 111055640920072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959660571) (lf 7896134284241535614992) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971869) (lf 8855401021365870575662) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676933) (lf 122605478920212) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 7305793435686459179020) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 9297978751853001097240) (lf 1826971) (lf 1826971)) (node (lf 4899512329) (lf 8265105215404137693238) (lf 4899512329) (lf 4899512329)) (node (lf 16040911055) (lf 1004423675128807474) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 134148203675686) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 8707755018878469062716) (lf 13624270987)) (node (lf 1974417) (lf 8265006121918684200988) (lf 1974417) (lf 1974417)) (node (lf 14832672917) (lf 9298167929425630068808) (lf 14832672917) (lf 14832672917)) (node (lf 13872528070710259417144) (lf 122610311299164) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83417800140907063963435012) (lf 864770297587662864) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 963875879145439276) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890977949) (lf 12818251784) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 1098986069003108360) (lf 2105567) (lf 2105567))) (node (node (lf 51129505521685) (lf 9298275985030361579536) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806492703664705601592) (lf 9150449850652492824628) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807751488355205487820872) (lf 105013293416468) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522841) (lf 6567806583544469602324) (lf 3522841) (lf 3522841))) (node (node (lf 6509830161) (lf 8265042148516679974936) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 9150449853951027707962) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 115461539381304) (lf 7852679251) (lf 7852679251)) (node (lf 3260743) (lf 882798990016839722) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 8707709977384637136946) (lf 1138823)) (node (lf 56628540203047) (lf 9298140881439586730008) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583948873) (lf 109964048269376) (lf 7583948873) (lf 7583948873)) (node (lf 13724936103172250681396) (lf 122608163815484) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3154255887) (lf 1008885487810928656) (lf 1062964968028962898) (lf 3154255887)) (node (lf 1089971177462849682) (lf 8265069172313467502620) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15101255881) (lf 138553498501216) (lf 15101255881) (lf 15101255881)) (node (lf 9298289549712696230074) (lf 990868890009567240) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147925125) (lf 7379517363785671557136) (lf 12147925125) (lf 12147925125)) (node (lf 35738222026805) (lf 1117005965339246636) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 134148203995144) (lf 6510321697) (lf 6510321697)) (node (lf 8657969249) (lf 76969572352012) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682637) (lf 981868287690637336) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 8855274924974350483510) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 122609640030246) (lf 16846250155) (lf 16846250155)) (node (lf 3375405) (lf 7305757411287486660628) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3539297) (lf 945859281344233528) (lf 1105927)) (node (lf 128655344124075) (lf 1080949679992438812) (lf 128655344124075) (lf 128655344124075)) (node (lf 63228026183699) (lf 9150512907644345892928) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549861) (lf 1062957277017636932) (lf 16980549861) (lf 16980549861))) (node (node (lf 9346855575561) (lf 1008926176385433690) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058227) (lf 1135002771930857516) (lf 12685058227) (lf 12685058227)) (node (lf 67626206978131) (lf 8855446079352376918102) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067180221) (lf 846770192460890120) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 109960827043856) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 105564793733166) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892547) (lf 945860934504169484) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 882782497342423052) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 8264952076524132401176) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 9298059833138968330294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138554371817700) (lf 1004418177033715754) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359031) (lf 9003074038853966594068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143287027277828) (lf 3211631) (lf 1062970465587003448) (lf 9740205143287027277828)) (node (lf 11745452175) (lf 7084387479601361141788) (lf 11745452175) (lf 11745452175)) (node (lf 14832787653) (lf 131954818023496) (lf 14832787653) (lf 14832787653)) (node (lf 16577781975) (lf 1099000918181838922) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 6862891436130552741904) (lf 12013707411) (lf 12013707411)) (node (lf 104465887019158) (lf 1135007169977434156) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956382669815962) (lf 122609640030271) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 134148203675656) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 8043744265628499492880) (lf 10537361547) (lf 10537361547)) (node (lf 1135011022429913244) (lf 7084369478396991160372) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876165) (lf 105013293023252) (lf 1876165) (lf 1876165)) (node (lf 3293453) (lf 9002893890470824935436) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 9150422813661565763608) (lf 1564815) (lf 1564815)) (node (lf 13490503876) (lf 9298140897932261146678) (lf 13490503876) (lf 13490503876)) (node (lf 1974385) (lf 1062972119552196658) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 103361072824358) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7453250302387237781643) (lf 3539321) (lf 8707854098070271393852) (lf 7453250302387237781643)) (node (lf 32439150206995) (lf 109961632350236) (lf 32439150206995) (lf 32439150206995)) (node (lf 47834326425623) (lf 119860592590926) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477940) (lf 129749620686943) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182836931262867980292) (lf 1008885487811002384) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064487979) (lf 1116998268757737516) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 122608700391432) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 1098987168514752520) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 7084252369413516525592) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559201) (lf 113261777895476) (lf 12953559201) (lf 12953559201)) (node (lf 13282196226605860044872) (lf 1062972117538930708) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473693) (lf 9002776801278559600660) (lf 3473693) (lf 3473693))) (node (node (lf 12953329821) (lf 113259898847256) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 8265042167208377647162) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 12818645048) (lf 7718199347) (lf 7718199347)) (node (lf 3244363) (lf 1062942977796014122) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 7305793452179133595690) (lf 286725)) (node (lf 12953329809) (lf 136349643374616) (lf 12953329809) (lf 12953329809)) (node (lf 61028197556295) (lf 136351925076026) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 134148203995192) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 8117459212916736180292) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 9150485866255372320796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038389123694614) (lf 119861129461846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255266907) (lf 1099008064269221996) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312403) (lf 8855220860888101011472) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 1008916274136809516) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 115461539381256) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 1099008059235991560) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 8855139800492854706200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 136351522422836) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 122606955348006) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 9002812830075578630164) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3539291) (lf 9002920932959310135346) (lf 872488965)) (node (lf 25841543503883) (lf 9298239960631389061144) (lf 25841543503883) (lf 25841543503883)) (node (lf 7584096329) (lf 9150485886046581620800) (lf 7584096329) (lf 7584096329)) (node (lf 16712114419) (lf 909834889686761540) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956875) (lf 1080959575597277230) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 9150566931048665137180) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843401) (lf 8265123242996786741326) (lf 1843401) (lf 1843401)) (node (lf 70926889558109) (lf 846758097832804360) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3691175955) (lf 7896044212248988041232) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860085) (lf 1135030259721961516) (lf 68723570860085) (lf 68723570860085)) (node (lf 827459) (lf 122604942049292) (lf 827459) (lf 827459)) (node (lf 17249050849) (lf 1098955282677284876) (lf 17249050849) (lf 17249050849))) (node (node (lf 6936696433977169445004) (lf 6715398552731947221016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 7896071254737473241142) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 129757338239014) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 9002857866071852417044) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 891820483057057848) (lf 2617368583)) (node (lf 59927477723179) (lf 8855220867485170778140) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698602707) (lf 9298140903429819285568) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1099000917779185732) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 6715299469142098378768) (lf 10805715085) (lf 10805715085)) (node (lf 134702322573461) (lf 12080021548) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 9298276025712291807322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 846774590507466760) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759285257) (lf 113259361976336) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472891) (lf 9298059828740921819182) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 122604942589964) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1062926485121597452) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 7379517368183718068248) (lf 1319063) (lf 1319063)) (node (lf 4899528773) (lf 136351656640566) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 1099000916034355242) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 1062947375842476070) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033385995) (lf 3424627) (lf 7305793462074738245692) (lf 5033385995)) (node (lf 1581231) (lf 8855274910680699322396) (lf 1581231) (lf 1581231)) (node (lf 1810629) (lf 8265069196502723313736) (lf 1810629) (lf 1810629)) (node (lf 66528440393833) (lf 122609640210514) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 8043483056850111528976) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 1008908577555300396) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057693) (lf 105013292728328) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 103361072824328) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 8265123208911926280208) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 8855256909476329340980) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1004410478975811604) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 1098955282677825548) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 8043645190834743672856) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 9298239977124063477814) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969261) (lf 105015977410616) (lf 8657969261) (lf 8657969261)) (node (lf 3227973) (lf 1062958370958917670) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286727) (lf 3162451) (lf 9003074050948594499626) (lf 286727)) (node (lf 319523) (lf 9150512885654113337368) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 8265123232001670463546) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 1004410481660166204) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 3383707) (lf 990899677141106756) (lf 86321394720901)) (node (lf 102816485367955) (lf 119857237147676) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430036119) (lf 138552827412566) (lf 14430036119) (lf 14430036119)) (node (lf 16980599003) (lf 76968364179464) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537345173) (lf 7379508356586416799760) (lf 10537345173) (lf 10537345173)) (node (lf 102816351084699) (lf 14362001452) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 12818645000) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 6936642381429482881036) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 810731499300421656) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 8265123228703135580212) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 14965735462) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 909808493555810324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 9003001997752602951730) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 837755296490553372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271053890732104) (lf 119859653066816) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16443662517) (lf 945863680263340100) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 1008916280780783688) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 9298167905236374257692) (lf 64324987412501) (lf 64324987412501)) (node (lf 1646745) (lf 9298167932724164952142) (lf 1646745) (lf 1646745)) (node (lf 68726792364093) (lf 1062930883167813640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893319) (lf 105562780467216) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977645) (lf 6863008546213539004462) (lf 35738221977645) (lf 35738221977645)) (node (lf 876579) (lf 860290892316508172) (lf 876579) (lf 876579)) (node (lf 17249018049) (lf 9002776796880513089548) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414155484147122316) (lf 8855220865286147522584) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 9150449851752004452406) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788191944845590572) (lf 105014769418282) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162419) (lf 9002902902068126203924) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 990900775847247928) (lf 13355901063)) (node (lf 1351139265865949226) (lf 8264952078723155656732) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14698569875) (lf 9150666030031676768320) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1062958370959122502) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 7895891089861657165840) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319574676) (lf 900819985864507436) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003542139083) (lf 9298276037806919712880) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104127525053) (lf 1098976173398310920) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805780629) (lf 131951059927056) (lf 10805780629) (lf 10805780629)) (node (lf 106115557138589) (lf 131953073193006) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693637) (lf 1098955282677751820) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 846753702739410956) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 8264961083723387158552) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 9150512902146787754038) (lf 4899528713) (lf 4899528713)) (node (lf 16175194319) (lf 882810542271004722) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 108856349229094) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476770955) (lf 3252619) (lf 9002893916859104002108) (lf 11476770955)) (node (lf 16174669969) (lf 105563585773596) (lf 16174669969) (lf 16174669969)) (node (lf 1613973) (lf 8265123239698251857992) (lf 1613973) (lf 1613973)) (node (lf 113643749955258445950943288) (lf 1098993770618060882) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944596496403) (lf 9297861653864642740240) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136281) (lf 900825483422728236) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846489067548) (lf 105014769303560) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105595) (lf 990899676335603720) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 9298167898639304491024) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 105565196386356) (lf 1564847) (lf 1564847)) (node (lf 135255904018630) (lf 1004418175557320724) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408153) (lf 81370840088596) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 9298023787849274884120) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 7600923351756606799930) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541484) (lf 108864469516344) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162439) (lf 6936777505910978658346) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 1062947375842525234) (lf 1106053)) (node (lf 1876149) (lf 8265123213309972791320) (lf 1876149) (lf 1876149)) (node (lf 1071978770998018190) (lf 9298167921729048674362) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 1004418178241675324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771571798154) (lf 3539327) (lf 990900776652734534) (lf 85771571798154)) (node (lf 133603213631667) (lf 138548935098396) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761481) (lf 138553095848026) (lf 1761481) (lf 1761481)) (node (lf 16846250203) (lf 846753699786227720) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626117) (lf 8855247882485865283600) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150619963546) (lf 16643981356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 129749620613128) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 666609717644263436) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638229) (lf 900803493190008856) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459205866317692932) (lf 9298239976024551850036) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040943819) (lf 122608700391462) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 1062930883168108564) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 882808885621522488) (lf 13221601413)) (node (lf 129204361715851) (lf 927827290380140572) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513271053890682896) (lf 138551351017536) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16712114405) (lf 107764958167108) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 16643981347) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 819750793317302316) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711753881) (lf 8855419057754612645974) (lf 16711753881) (lf 16711753881)) (node (lf 139105067245805) (lf 6979633160) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 8855301925681393827856) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 9297978763947629002798) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 1004410478438940684) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 8707664920497642422284) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 7084360455804573614104) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 8265042165009354391606) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416036) (lf 1004410480452206634) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326259) (lf 9003001981259928535060) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 1062960569982206008) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 8855256896282189807644) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728709) (lf 117661166649416) (lf 1728709) (lf 1728709)) (node (lf 16712130743) (lf 111057654505546) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 9297843639466133225488) (lf 5570453523) (lf 5570453523)) (node (lf 31339772698647) (lf 1008906378532012076) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 122608700391487) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 120952453529608) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107144219) (lf 8043708236831480463376) (lf 6107144219) (lf 6107144219)) (node (lf 864795044787683484) (lf 8855446057362144362542) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1941733) (lf 860280997248581652) (lf 1941733) (lf 1941733)) (node (lf 3178765) (lf 8117450174931155845132) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 7084387477402337886232) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 8265123229802647207990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 105015306682418) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 882808885621522470) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476885643) (lf 3449251) (lf 8117477222917199183932) (lf 11476885643)) (node (lf 131954281660560) (lf 8855301932278463594524) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443285653) (lf 9150666034429723279432) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710125199416) (lf 1062972122370768988) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182728842672787832836) (lf 900799095143497744) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 981890277923356716) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353243) (lf 105015977410568) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 990900775847247880) (lf 2105535) (lf 2105535))) (node (node (lf 51129505521677) (lf 702645107706527768) (lf 51129505521677) (lf 51129505521677)) (node (lf 96718788228421268288241696) (lf 9298023803242437673012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 81370840555540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 765693304271880212) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 8855337958876459368472) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 9298023806540972556346) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 122609640030264) (lf 7852679219) (lf 7852679219)) (node (lf 3342663) (lf 891806189405798442) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 9002857882564526833714) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8855446045267516456984) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302198289) (lf 7600959383852160712768) (lf 5302198289) (lf 5302198289)) (node (lf 13724918087124272316468) (lf 1062954528037240892) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301739535) (lf 83567380365336) (lf 1062970465587101788) (lf 5301739535)) (node (lf 1089973376486105234) (lf 8855364982673246896156) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16711950551) (lf 136355548954736) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 76972793364488) (lf 2072701) (lf 2072701))) (node (node (lf 6641530511650192507012) (lf 9150404794865009737744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026797) (lf 1008926169741606956) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450695200) (lf 134155384815624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 846753699786440716) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 1008889885857513496) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369576645) (lf 9150422830154240180278) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 122610311200806) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 7453331363877431509012) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 990895278289027128) (lf 1006706695)) (node (lf 128654538793098) (lf 1116978477548273692) (lf 128654538793098) (lf 128654538793098)) (node (lf 12470512453668972421186) (lf 9298086860234290741312) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 1062957271447494724) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143082815497) (lf 1135030259721961539) (lf 18143082815497) (lf 18143082815497)) (node (lf 103915996995733) (lf 819754091852234796) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398278171) (lf 8855446081551400173658) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067049149) (lf 882798990016725000) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7896026202252887867526) (lf 7896107262643771342864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570810909) (lf 9298023799943902789678) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 891789696731381772) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 8855247886883911794712) (lf 778263) (lf 778263)) (node (lf 8486430125394151096454) (lf 113261912113206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554573168868) (lf 1004423674591936554) (lf 138554573168868) (lf 138554573168868)) (node (lf 3424567) (lf 93462246801446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3285391) (lf 1098999263142838328) (lf 1138699)) (node (lf 16040452267) (lf 7379535384781250838556) (lf 16040452267) (lf 16040452267)) (node (lf 16443482323) (lf 136352864600136) (lf 16443482323) (lf 16443482323)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 7084252365015470014480) (lf 14161191059) (lf 14161191059)) (node (lf 135252682399922) (lf 864793387331960876) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810525) (lf 14966128703) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 882808885621522440) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 8265105194513416765456) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898681500) (lf 7379517383576880857140) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1892455) (lf 122605479067668) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 891789699013197836) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 9297996766251510611992) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 1098976173398417458) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 1062952873400696870) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 3187075) (lf 9003002003250161090620) (lf 1155085)) (node (lf 63225878437907) (lf 7600959364060951412764) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672326) (lf 123159127523406) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 129757338239080) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931263069331460) (lf 1116971880478507024) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94902964506261946789871642) (lf 1135012667535654956) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101304989) (lf 108864469516296) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 115455700910088) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 7379400274593406222360) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559293) (lf 117659824472116) (lf 17248559293) (lf 17248559293)) (node (lf 13282196226605860028488) (lf 1098983322371915796) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490077) (lf 801722101290909716) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 117657945423896) (lf 15100813469) (lf 15100813469)) (node (lf 5302214727) (lf 9298059835337991585850) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395719213236274) (lf 14966128696) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3260747) (lf 1098971775351849002) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p31129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0e3c381c28e8f1e0c0e140158e8e00523a1c74300291cfe39f80148e771cec00a47378e6e005217fc36305fd0c061b1830086070d8c18144cb8a16132a263c50b098d11fe286847e8907143424144878a1a121a240c50d09011216286848487cb0e1c1f243e9870e0fa21f1c38707c511161c484448a3f142428f51938a26464a8c6c1f72319461e1b59186a1cb144c872516d86d245b28b7c36b22dd44563909114a2530e3c894512b871e44aa899c6112265446e1c7911aa1e70e0c879511186c6444288ec38f223943b61c590eca233144c88c50b989f642e2132c36f04c9106628b841887470e2c1d144d58a2613521fdc38f07f50fd61c783f487e70e3c1f944138a2e104a208c5170821105e28b841685bf0db416f42e386da0b8a18cc36b06310c4e1b5831286230dac18844538722114a1e0c38d0781124e28a849285bb0db416e42e186da0b821e1c38d07850efe1c683be87770e341dd43bd871a0ef21fbc38f07ed0fe61c783f887030da41c044dd8a26137226cc51309b1135e28984d689b7144c26d50b3871e42ca290c5110a4143de1b690f68ee321dc3b851ab9e3a3f4c1248fbe8f0b1e140e151a980620e6a8d3c0d322fd469629d8642a3471f0440ec83b10391efe43b87bea343187c1cd919f8fd621b28cec0d122fd3f067ef8fc104923c7a8cdc25d233301cc11f51978ed221b28cac5b10b66150a8c9c16921c94646348868b0541463e05980af00450e6e1c1839aa31b1424390851ea3171a3c27d86d48f031f843c0517183ee45c28c4c20102a1461e3488312a30b17342e58542a3070db409882dca30320dc43ac87710e93aae8c08eab02fa05fc7464eab9d5605e474e51819d4e3a5c0bd8ee4a2ff0e0c01880fb22960e6a534caeb14f229a418f8a3ea2fb27b44ee831f134545c628487210a3e445c5d74aeba2e22bf41908aea862b0dac18a517b838a073c0a85179839a076c0a85177a2e607e40e781aaa2eb0a84011823302ce0c5a142c213050945ce0fc8150a2e30ca419a8bf4a2df1a4418a516d8e520e028b5c565008a15ec8b4c05922cf21443a9c8310ea545961b4820306a20e0218bc36b062d458e1b58691062d45860af81aca2bf167c03d8240a2bb1c3c30b86b296eb156c162821a96d3152c2bd4b5d8bae174c2a142318422018411849c5927a29f40418b008e73092439c49c187ae152c1cd49b3938a26cc4e08b5d05ee2da24e0c2eb05de2dd24d9c9c5138226cc17689b6a2b700e408f5159992632842708c98a2af00bc1ce515586d6180c3038312873b153c1ce47398a9e161c1c1821100c200bc39c47eb90621faa8a9c55b0c851da64188768a2a300d410d514f8aa61b2c321514d870605ec879884b22971fb43b5c7d30ed51a7629c853b0d39105628880ad082945261b4873504160e028a3c7350a41451639486d6a287170c1b3809d04b50de6389836103ee0cdc1bc51418e2a0dda1ccc3830a9e0e6289fc061221144f61c685170a2a0f0a89dc26500ea02dc1fb47af90fe1eba89ccb130b4e327289bc201226b02b4064513381d2114a16cc36505b144c63a687e4a22b0d8488a512f80560e62896c38d009a02dc1e1512b80e20fd2894c16102ba0fd2893c515026e008c0ad81e0a24b10b421089468f4f223c3d35123839607740645121906a1de64438778a23f1a3434585428137165c2ed4097812e006404d511d80e20fda36dc517016e1b6a88dc07107f14466349844d09b1445e3ee8839907620e288ac1f706f5444e01980d9004544463448159060144161b586990b961c2a0d8c61101d20a720d7c1af038a06c286dc531220a16ba425c2af01a203f23a6c8810e991cf63f2873d1096436a887c6910e15443639286d0a2171aa42d75109804e0304044439587060e52883c531220b215443f883ea2071aa4310510187060e7287fc39921fb16bc87dc7e710b321bc42c50f98a6a08fa3ccc6ab0c411d063a0886b0c411ce611887990e721f8c1ce50f78cc204f417047f98ff221fc3f150f582f6022a879c55100620e72878c0d301f91d9e42f8766a1df1fe443f8756a1db00dc1d150eb829643a633a887b8ee620ec43d50e78f7a223c43850e58d1e1362871c06f0121437e1c790dea1c316142d750df8b3e01ec1fb50dd8c3e436e295857aa1b33e241658f98a1af0b2c15e8f8681b3036c06c81e0a1ab1ebc43f8868a18f15ec3c7d0c70f1d1b6e2ec84148db31b6437786daa1a7013c01147978a2e10523a4c7490f2d434643f87f8a19f0b34866c55b04351fbe39c87eea197001c0008567043d43263f790c790fe2122862c87f0f31430e3f887fa8f8b04cc0f042f98f8a0be240ac741102900260048001218315941d548018e7a212a3d9c7410f651fc639e87f08f2322043c847458e8a200285fc87f0f1d16fe2b3857a827707ec04781a8826f04dc09d80228b7716fc29a85baa17b04e409a8022a17704bc0968022a1731a3c0b084d8838307040de868306061ad43e3888f11052ebe1b083788187020c06149c5a1722ebc17a82e913892ebe85c8baf05ce27b285cc2f305ca0bc44e950b78c0e0a7285ac1c7039e06b2859c15d02c20fe2858c5490cd61862857c1c903a206b2856c6f70dde057c18a50aba082179482150a998b610b449e50a7884e107463f439787060e5a852c1f706ed) (ReplayFast.packedGroup 6 0x42f4011828b05c1444e0379112a4f3109c20d8a9ea4ef108454251b783d6055c27191b70a3d49d617781230c920b6a89cd139193149ce27084e7147149c6270898aa4df07c40a54ad38c8e19c2073c123024a2b4a071c0e701c607828e8c15723a149b608d81a69783048c0928bc0a4d7057c1a481a6a4d307bc199871505e20dda929c36b02be0782905c0b50b9e482a8dcc15f062d440e02991fe996328a42708a1a980f1c742d3868109c21ad25a8c5012206493c65880ad04d209c492d925300fe02345a88c35162e07dc90b91fd180e089418f91b90fae1e7c1265217847e174490b4cb18a02326c65892678842320a658d103193d32b66568cc912e2108c6584cada4ce10b42128caca4cf25b4210895aa4cb176405b8416a3a70c7c11291d2a4c70b0c8f75261832e036292ec30324ba2eba92fc1f7044a0c7c344815923720c0c92ec7c90fad496e0fd9134a4b301bc92b5223a4460e6a92bc595047d49562e1831f044a09443ce87a30f4e1f6c12d81b72299440e13a9102a3fb0d348fe524b83ee46e2881c95124a609cc13581f50846492c2d185b10bd62d446418c35162e440c6038225063e46e43eb879f049d440e348834d2205492e92984230e4a4294641510382be458c9259103047d494e2808c9aa49f493c4a8525182be45ba927cc9b085a327a926c2e5123d492e0e8919b062d450e34491428f8304ac32781c30f820b62924c815088948fe91f81650531491e0218220a47f06c491f829aa48b167412052438d021ad23b9c7730f81490664d84e7152948fe30784d8a47b09ec888523b81ba0a6291cc45308f1070611281c0a45b111c37c84d8a28708948a1922d060548de0af81aaa46b05a426d5233803e047a3b7c76f030148c637786f309b648be0e887969117222c0c3522d8f921ea2915c27905c148a64008840a44f0224912c75f0fd9488e2bd922190021f92857d0af0191479e0ff91e6a43f0eb4208513ba276147a90ec335240d486e3b892198fb20dea90bc59f0f2d48562b683c0a42707a48e487dd1072139c8c65211841245ae393916aa3ab08fc11d859f23a9483e13a85baa41b155c10d520b8762105a904c2730b75471e0ff8731238d481e5d781870efe1f72902c08f224d480e3d9873ea403056c0ae8022a3ff048c0a551fd82be458a8fdc15b020e06aa8fcc6f10df21b5a8fbc5af10b71d7c42d51f5a31611940d551f38cb21c2a305c60b0e1547c62e3825aa3df00e410d51ed8d320c5a8f5c1550642061a8e4c339239108be196822ea3d305543418302a3cf1cc429051e58b2a08f23e2c5150f89478e38a91e1975e1ad443387d68217042c0808022a3bf08941814845908a206c24245018e4e140242bc80110ad47760eb815091270ddc8a3814a8d6742f4171464d8d3613722e2c64f02561212117c68302aa0d8c273871303d6142441988350f8e1de44338303060206140c386b50d66224c03085870bee03442d68855218a1ebc41f822f050a19342e28842a3b704c417051d98a6e0a728ebc033012547560b584da91171e0444551d382b247463448302a39f18ac3684295852a0b728e6c13105c5472e1d78542a3931c545d751c789fe14828e2c16109b5470e0e880c8a383055c27284c98d021322441c1f9021e06a20e0c6830d6a070444187a704b546fe0b5869b09b546f60f4914d8e3e2eba280c501229946ee5d782530f461f6a8dcc721175d46de8908186a36b1cdc3b180faa36705540c351b180e202628d7c68f09b521963ef8864a35b0824290516b89fa14823b7c7790edd45360ff8520a28f1dcc3ee5141902a1fa289fc51f0d6a44ee4338834a25f1fac3c5510b80e6440e03d8796a1ff070c42350d78b9e105a860c551234142962e785ee93831c4c44bc4e70a3d22560748611053d224e359854d0d6922461c190fe911f0f448b5488d871e44ea443c54d220522162a6910a8187079c06148818056270243fc511228d21de1b09140873b0e0c1ce486f870644ba435c0312299218e124913e90970e14860483b8062212a418c2c921ad0a06109828086f70d841bd425b86ce096a117c211045d0fae1c383ea87530e141d442db86ca0b6a110c20f0441087e107821e87cf0e1c1f3428784260a1a141c213050520961b090a486ef0d841bb437586c20dd21b9c36106e51f86018839688870e2422143ab870a0eaa21fc389087d11061c484408993142c26447878fc21e1a3efc7e10fbd1f463f087d08f871f843e147758fc21dd20e1c83b03851dfe41d877e8fa720ec412477390761dca00ac7d300291d7e3e9875e8eab1f4c3aa47b78fa61eda3a1c8310e85202e418880a8ebb20c43ae486190c621823d6c8630f591e8e43187a28bff21dc2ff47bb90ee1eea40dc8771035219e44388848f93221c3e447b9910e1ee23cfc8870f3d210e44788428e8f223c3a34821911e208240cc88f10311f1e44787c68f7b223c3de485f90be21aa416c85f105920ae437882a900f21bc40347fd90de1ff23acc86f0eb1172644085c8900b2204402483f90fe20fa39bc87f0e6d203e43f880e8ddb225c376485d91221bb2423c8950dd9211644986ec9087223437645ff90ce17fa2e4c85d0b9114c6421853090832104298483f907e14c23c6c8470a611e2e422853083871e2c0e147898f12070a3c3c78d0385)) (q (ReplayFast.packedGroup 6 0x380415a8a49057a387c33e8aeb1cf529261b5836d053614dc8a8422da2fa4c0c1168a491a5545f61b5836d058648ea524c36b06d245f415e8a4906b145f60e581d31a5e069c30a836b0dee1c141b48d431a0f19f43358a68845b2dac2ab89b1255a498c15182bd045a355c6dd8daf0062034c68380fb028e33ba683c7670fd243ca116cd071aba37d401885f501a60e0c3da820f1bfa33d42b3888100861f8c85f8737107e08b410f4d07a55a0a8c8be8d611c2a034c70d8cf71a0e0f5c8bf4aeb8cd62bac30f919701f945f695682a30c2a076437b81cb0e0a19f40a8917d1cc635d468780d3028e0f548bf517d86d60da4335917d1a0e35b467385f500560f5c8d04d078cd600c40a38d070bea0f4c8d04e3d8c2a07641b586f703961c141b48d331c7a155c9569263057a35947058deb1c6e19f467c81510cd6051c8be5303a60615242a88e36a6070dac1b692b10a963a04980c607058a0a6a958c27925620b1472152ff8036008404a52fd803a025297dc16f012d39be0658e6ea5f3006c01080988f33010c1ea92d880ab010c0a38054845717d43cc421d8f6a083c1b5836d06d22b3456f821d045620fa97bc5370a7e16f297ac66b0c3d4bce2c38884a5e312ec1f452e5808a4b92975c5650bca4baa977c36f06d209da976c0c100ad4bae1e68578a5d3015c973d1670af14b961ff83aaa5c74b8c01580271a654b8e67c802f19c54b862b28578a5bf161c2a38565079a17942bc88570b59430e86183e68f371e6c3ae92a8a5bb2e841778c269cdf034c1b5836d13620a843038e6ea5b701840318db3254a389a96cc02b073644c402b52d781a2357296ac45509b54b4e3f1839aa5a300ac3f687e50eaa200402c82ef16d14b3e3aa8058a59b0bbc17b8acca59714e42de45b58a7216d2964c5dd0b714b1e29985390b714b162bc92c38bba16ea960c0d70e6d4afe43d8148a57b18fc2da52bb8c7619f295cc04500b14ade3358b86a56b14fc32152b3808a051c02c52b186d60db472192a71b9d4abe3f5886ea5571fac1cd52a586d60dbc6d4c59f00f6090a6d2c587107d36862c683e69b23281c6c4cd89178d363625d8a8e9b130bac1778c349b0b20543fa4d538a1e02940e14d25918e0bb44644ceb88ce14825fac6ff03a6115c23384d8945f164c88d43a98aca0ea24eec4cd2235275e1e9839a936b0cb456f49b186d60db44d5c0e90c220a824c9cc4f05de2eb23dac7b5145a36146c689b506d61bdc1b6870506d236844c98d53059a0b0c1648da90cfa36246c8866b14d20bf45cf810d17ea0bac8be49938f6a28b46c28d8d136a07641b581cb06da0da407689ab13620b141658d891b220bf46758151028e270c4c982ed066e45f431a89de936303b46d087b5145a36146c681d906d61bdc0e5870506de36a433e866b19d605440a389b1134608944ee49ab81da1ed45168d851b1a07641b581cb06de0da46758151028e275c4d58225132928b61b5836f25411ed66c689b503b21bdc0e5870506d228b416482cb1aa636a43da8da10cfa19ac6758151028e27b23dacda11a4a26d451682c91aa600b41658da9057a36246c682a30a921ed2516cd251b1a26d41b581cb03a60db41b48d911b4a4a941668d53034e05e45168a2f14620bb41918a690c6a2902952cd251b2236946c6836b0dee072c0e9836d0e0a0da49528d53034e05e45168a3105da19f453452a59b5234946d28d8d136a1bdc3828da10cfa19ac1b5836914d24a9408689a29b4b092c1228da4a54b0db41b492a395fa0bac56d4da59b4a36145b5c36b06de47923dac5f701a228ac14287b50f5e1da443480fb05ee187a515c2ed05d626de07d91970c3d26d65b58d531456364495581d906d6072c1b48ceb02a236340a389b7136a0c7c4c74a2b96d628ac0ec836b0dee072c0e9836d0e0a0da495192a502a236341ab89b303521b3433e52a58dfe0dac37b836922a20d5c2ad81a50da128ae1b5836914560d6451592ad1a4a354c1b581cb03a60da46c881a702f24a94955c36b06da4aaa515cd5306d60db45248d9114564aae15b82ab1b523624953c607053528ae9568d251aa629246c881790396074c0d383691456292a524d2ad06d6072c0e983690d9e4a9a515d2ad06d6072c0e98d912556069c524831f14554ab62ab9150a5570dac190833515812dae01c8b6b241a36925b5d2ab219a36a41b6836b2476362437f86f706d2168c9568d910da60ab43558b7714a20c845b552ada5560dac1b48356a55743341b6836b2476362401c86ff0dee0dbc1b4821b0a6a155c11e8da51b0a4aac0d186d106b14aae2d18da90dfe0dac37b8d910da60ab435582fd16d54aa6030808aa19b00e486652a783520d5a952ca4b14920c8c52852a386d60da41ac52a180de08ea94fc3c90aca2da25afcb5f13720bac5b6529d90be187a94dc5f70c3d468e8d1848490ef0ccc43b529986c61a0c4215297a52e10a420d8954a52f257c20f8ca48c17183c30552958d061ad2949c73123594a46323812509094a3e021802b00b244c41cb50d383c2038c869528d8c8e04940f881490eda2064242928b874a0f72944c16b0d361362943c0a70152008a43fc20b10fd0b6e327812b05b54a161a0822523d14a0e2738186a50304943238482a4ff1f2442e499b8842266a93ec4e119291f0e3e1883ca4f7) (ReplayFast.packedGroup 6 0x3a144428855218a08c417d835ca6bb11ec6bc932726b61bf437a9340a6b711ec9acc46b1af14d5e289851700f6167c1fd53558c0e0a7a9a8d32b1c3911ee23d847da64e39fa23dc0ed08f611f471d846d08ce3a142d1807f0dfa1bd40e681d51cea06a436886a9152d11f601680d3071249fc8ab447b82f639d40b7847b02f639d487e935088f7144428984098d3e1412203c47d08f6102420390fe94370ad46ff40a381461a7c50d85110a2614140b790cd88d6119c22a84691af238ec7338e85006243cc069927e8147433438386f50a2217bc0518a0326a7108450240a38a2e27f2050c0a101461cda866d0cd08d6286a866ca091af2286c36486cf1d0a387415b8e851436119c22a8e3b1cce00c42a880d30bea43329a8c4671c754d3e0e681d5265e4ab40d4534d8ab645429a5c30506b14d2628a851326694d1e28a85130a2e0eec1de8539003a0fea9a0d2970da14cb62378e3aa32f18fc36a50cd81f6465c3104a1b9cea1bd450d90cd0dfa4cb436a83552682144c9a1ca0109c626029a0c51114054cb650d90cd1d0a37fc4dd82b5265a35e2866ce750a224334501933f89c22822866c5131401286e73a85110a2643344dd8a1b0c7e49c6938933f142e139c50e533f89c613945114a1ba19a26ec6ff8e75039a075450d8cb1823606aa50dc1db0e06144c1aa82c1069e0b8465889cd13ce0bb431d8a1a996314442898cb113d2273c176863b144132c627089ef13aa0bb431d8cb0a19b39d49a093430546156c99f82a321994d0e15185110a2649c42ad91511a8e05ec8f78d78a68339d49a09342a68b11c46bc53439bfe0a8c0ed87030ab645446a390cd1af205ec319898905d20b8c4bd534185461bf437a81cd03aa4d040d692ad0dad4d061a9834d054637fc0ed87030c6618f431589b3267e0b84083829ea67f07340ea9151035143f6289851722560fcc86f83f5264e351c2c085391b86007473f913d049239341c2854f21fa455a99ec0a523e1323e28a8513190e1384647533ba66a11e2996c6fd0dea185499786d0a52f00e4867527fa29603da631d27f18c612bc9964c638a22145c28a9297127e31b42118c62a4ff09d493f53398a2a252428a85172672108c63d53398a221454644527f8a221454644927f0a2a145c2108c7aa6671d643a7527f8a2a322a91ec68924fe48f2996c51513fd037e06f8452a647217c427526d9a8e4c842a5932d1a6249b4691803107361fb43f2876b10024c8c99c93331aa211a46a0817d01fa0ac469653398a2a144c06580d301a234fc694861108a54cde06e915aa4db4cbc6a3932d1a621bf437a81cd03aa1c0c99b80311a460b341618d2d0702354433e83150cd649b453453378546351c9968d312642152c696839b0fda1f943b58801264619ac6a882cd058a348c69480d101fa05f42348d40a66b0e44899532da65a4c842a5839b0fc61fb43f287af0ed6200499193351a4634b4332866b1aa20b2c8a785f10c0a181c69f8d2901a60a9c14282ef01f54cd6990932d0a960e6c3f28801264611c46a893338cd634b2998d28f1a4d4cbe2ab91eea65b00c4691932b8aae4ca616491eea64f144c28b93258b260fca991c54b1a4e159c2bd932187ae339298fc647024a1c6c17b837b0fb21dc440d8875029612141e88674a4f31a6c0b58316a3c31c5434091e08bf717ec3418286a4ef0d2c8b74a7fa4f249dc53f5271930649c44c2510f8e4a443a98ed2210af1470e0e291c2a637012c10f52f180c64bc298cc06301a605ec25d80fd0ec6434440783e90a5a11123adc7670eb54c5e14f853f04814c5638085eea20f441c98253138d1e1352988c5950b794c3e2ca85b8a61b19742a1530b8b260fda984c59f07f14c1e0318088a60b17942d653038ace010c10f5301860a0a7a972c0630b0a0f9a958c56507a201141d5523b8aca0f449724d85888a361442542318b0e092411852078d221b4a743c567248d39be1ec85e50af139a63c8873a9cc71dac07d4e3d80f201ec18b4e1f86ee38566ab86709beb1d1c3ea4dbb83d2481a6bfc2d31c0135ee06b85fd088935b62c985bc9ac30c8c5614d578fbe21f2609cc13182e138c535478d850e1edc3c64d4d8e3619c46a4c87d0fbe0dea69ec71b06f5011e19c8aec802b083c0328047002934be25d84449a431d243f64b378a560a12515c63f06b526c602192d8843b0dac1b6821d045b0a6414d801b045714dc10d421d845a45f498189b105460af46a4821d1bd635746fa8b371bcd08766a482bd054608b4524917d260626c43da820f043a34cc7168e0b145a0e242fa822b1b6621a42c3883f0ace38da10ec2a30f6a083c1c1821d1ada34846b085f5145a1aac6ab86210b0e21a441f85671ae908761c186f70b461bfc36982a306da1c140188d3d1cc617d40698d2f145a19f46e08e1b048e1aac1158a2b10d22cb410e82ed15b934be6978b379a9a08aa515c36d06de0da459f8a2b166d34f637b85a30dfe1b4c15187050cd619f46bd85f51a7a385451686ab1b76091c5964d7b8c3e353643687eb21e535261518a4922fa4c0c9588d7f1c0a39bc6a48e80845b29248be9303045a4ac46bf8d4d1d0e3a0473792ad054638146a4cd1b15d70f4c0a3917e94930dac1b69300845b45f498189b106d61bdc38283690c2a38f41168d7b1a9239a401880d30bea))) (q (q (ReplayFast.packedGroup 6 0xb1e30380dd058e0a7a411c66516d10e9e357824b21c1028e1d384711af2028c68981471bfd1cfe99980568bf7012c2b483aa874f0e9c71d85fb08ce39d422b8e670a26145c8958e590976144c28b8c7d0a2232441ff841b1c9a0f6c62c45fb874e38ec68984671cea351c0ef81cd03aa11bc6bc81a902f6032406088e088fb205439f443b8ffa4b921d3ce85074e00c46bc845b1cce17d40178d47000a154405181410dea144428a87030a26145c33e84b908d60f1473a83950fc6203c22284bb225639621d3ce850aa244043f4885f0bf617d41d3843b1436187a21dc0a31d0a17ec2fa855122021f8c40783a701a6110c076843907261444323847909be10ec15a861701e611f40f887190a3e460433a447d993a140c548443b8a2217d42a891010fd2217c3f6876b0813144c878862102de10221d3ce850bf617d41d3855122021fa442f8d7908fa10ec310447d88fa35e474285fb074e185c2358e75097643f472c447d9af23a142fd85f5074e154488087e910be186421dc43b09761aa423e8e588bf70e9c742855122021fa442f87e30f5e1fb40518cdf0a2a141c2898e67072244cc6ec935b002b17dc3b5855107060abc41d80d10c42187c0f281570bf60a1c14284e5098e0cb40918823104e1efc3e8878724ea00548f443a79d0a154488087e910be1fb43b587e30f5e0e0c0518cdf0a2a144c1d38e67072244cc6ec82130bee115473a845b1af20abc41d80d10c3e07940b88285102e139c31048178a22145428385130a2e32d4653812b2502028440d8782874f3a142a891010fc6203c2fa844501a635e41d3843b88d639d21d3c0a31d0a154488087e910be17d43f1880f087e1114069843b1cfe154488087e3101e17d422280d31af21fa442f83a70c421ab49a843a79a26154488087e3101e17d422280d31af203540658011014610fc0928d7b0fd220b43f6875f19be144428385130a2e4ae41d386a30d5a185c70e8817095a330465481f109ce0524553876d033e1d1c6a3809f010d205e70e82a31af2028c0a085110a2a144c28b881709d631bc0b783cb023e393400b83bc902f07c427381490eda1dc43e387d9060249a41ea8bfb15020d1461043a7905a217c2a883930282144428a84e9074e186223dc665097110ee26f85510726050437e86f50a22145428985a30d521b4466186210c320bd41d3c665251a12e2051c47b1cb20e9c2c280a31c7610ec73a886b1cce12ec00188171d0a17d42228011000a0fa43fc839c8007161440988150ffa1fa41f480030739205e9a280a31c7610ec73a886b1cce11ec72c84bb074e161401880d3073a1f8c3f690d1101e1dac978844501f6351c2fa82a3102d21ae21d8e75074e028c71d85150a260e448998dd908b635e401880d1073a1fb43b580f701f605ec15182af1a8e205e9a68e8488774d6423d8e59087601a46e180631a8e017c0088003102e1fb43b580fb054611a474282af056e376470e830522a214d4120443b902e1f8c86883a708f639642c283e908d635e4435843b1ccd21ae0518e3b0062205c3f6876b0a2a144c1c8913308be37644358e84902f0e9c0518e3b073a00c49ac443b98c610ec68983a7014638ec2a7847b1cb20e1c01583d510de1f8c6d1820f00861cda051c46d1d0a115c73385f508f63964233846f014639d46bc87ff0976034c92440a388ae399c2368e8508f639641d385a301461bf437a85110a26119c2578e750da212ec354881718e6106c66148178b0a12ec1f143a791060e9c2368e3a874f220c1d38d471cfe11ec72c845908e211a47338d791cea034c01884bb1cc644042928445102e4ab43b582a301f5398e44184591cce11ec72c84691cea12ec2388d790062034c05184b11cfe1f8c3f6880f0ed6111407d80f70be20a8c0be914f1c39220e4418e7508d6398a3a0c7410fd1398e4418e7508aa35e473380d31cc5433629992ca9cc7220c73a84671c7600c473f8e850a22144c86690f302de1fb4282876b0d9e03ec15b8e1c91070e9c6a38e7f0146220c71d8555114312bc876488389be39fc05185110a260e4c4418115021e228454dcb83149a138c5c048a19d0a4ae46ff48839c763a1428a85131af211e401890f3072244cc3f68dd90ed621ae06882af01f50e9e43583a708b2399a1d3c46908da11c473a847b1cb212ec051807f03aa220c71d802f00c60e1c63185150a26145c6bc817b01a612bc4508a9b01ee2a043b183a70e6e393401e83bc92af03041ff895690d739fc4358e631ce94ae615993509cc711ac6bc90cd0a22144c0b781790a0a1b3c70e486b9cfe21ac016802f265a35e2435ce8510d611bc731845b1ccd398e7428e3b0aa244043f687550fc6203c868847b1cb2018c0518c630bea12ec1f284451af6032c6ec8115095e344c7318e4d074e4ae2731c1db0a2a1c0c28b83bb05c614ec14e486b9af221ac71d85551cc521ae0bd886b21e637643f693490ed6399c06980f69cc735e423d8e590076086c151931908ae399a23dc47b1cc6399a9adc45b1af14bce12492f29cc71454289851707ea0fcc010853f08a5221673187ec88f7144c28b847b2256351a23dd357014611ec6bc93271cfe4d6c73a935d1b861bf437a8511039a07542898115021e221470e83170d5e05fc6098a51063a0e0453d4885821e04541248587252e) (ReplayFast.packedGroup 6 0x6a42c3824901aa151c2fd8d8308b211b46b78d67005e02f439f8739112217f417d869f0d5e356c6b182c506b917ee2c38249042217ec3548d6708ae35bc1c486688b17004c23b846b0b1517c69108b688b1711bc051854726ae162c2f88dbf1b6e0e0c22d8dbd22ae1fa43f2885f10021a9c2fa86188d4f4d5c051877516d24a7c1e293471b71186635486188be311bc051845b0d4e17c42388e468be3028c237845b0d4e1dd42a3873f0be211c473885fd0e72379417d80dd05860a7a3bac0a30ace11c46d6473f8706161c108873e8d4f161c10885470d4e0e0c2fd886b1cc21d162fa873fa25e455a353c587049208442a38e310d461a9c71a458b88de028c2a3935708b611c42c58db71c621a8c71a8e47042209242c386a787121aa4334c5f521b5162e9ab86690b16371c3358db08cd30f141e483d7268e34022c5c587049200bc2a3839b0b161f9a2fdc38325e643ec8ab4477814635f42fd854b0a9211dc72045fb8146004c6be845b1cda4d5c6e285fb0cd2144c28b83f30b0214d42378e41005e4b4c1c48211107e17f49318ddc88ef11dc74546878bea187a334c5671b4d199e010811e8bf70f149a38e51079211bc720458b90b24c122c4ccc509c6332a2b1cb2709c62c82297c0dd023d130e1ff85fa897f48841cd43e187ae21ba1d3c54b13ad01061eb92d08027004c235804082ef39c43358df682e71654120412783ee1c841bd9117231902fe0218c628083010400940bd87ae33a2024c779106a147a020c0a31aaa33a42338d67008211a46c140418a92010c01383d707361fb43aa92ec802701fc05181cd03aa141c1d380131ae635ac66981a91b060e1c03185490082359c01791010fc61fb43f290bf21a21d543af880101aa01241f4852f0b12162c6aa8ce900860f5c05f873716d2016411081270cce19ac33487450291012606a8549005e44043f4885f0fc61fbc1c38cd30a2a141c28984bb098235bc1c891331ab6084c2fb80bd0cce19a441f858907c2211c40e817308fe120c1e48049075505ce28885150a2e32942718a9881ab159c6aa40bd8bee187c1548d5e8083010405140a5952a138c64d404188ae35bc25d807f03be073428980a519d203241ec8040814b01fc0ef81cd0a26145c1ed8d6919d203244ab401388de004a020c0c11281004e51c83a701461bf437a845b00260e0c2a5802f008202947298e5d0bea44043f180bd107e084c6e988830da2396c35488b8817b159c6cd40a58146152c1c1845b0a0e018c06a8cdd1ce202941eb8881017a1f8c3f687e5217e43443af880107d202fc6ce856700863a1c10f928f0af615e432485c3024619a426140d5805e4bc43fc9100814b116c685404194720e9c00980a308b614a40528e531ce2018c2c4858b1a16116c06080bd005e152c88087ed0ebe02fc1eb87e510023374283808702e61cfc96c86670cd2010487f40bd87ae152c01f80bc814b14b42948a39074e004c01780a30a96141c88087e3101e1a9c66d8e5d1a0a12fc6bd843f088a004400680d50d0e02946cd40bd817a4b6205fc02f02ee02fc04340a587ae1f8c85f802f1d0e087c2b192d1014a1f02343c5130a2e31f225fc3d719b600bc2a591010fca20043f190bf0a52141c34384bf1b36010c743821f251e15ec96c85790c92170c0918669017a02fc87f47458eea1bb2353ca39074e004c01780a30a9644043f1880f0b0a286c3538e8b1106379239fc54b07ae15ea353c3a71472004c01780a30a9644043f1880f143612ec2c285130d4e1cfc1eb8c588e7f33cc4418d188d4f0e9c51c8013005e028c2a591010fc6203c3f288010a520f142bd8a1b0b0a028c3358e031106372a009c0a31c56391c009866b1bd91a8e2b38d968ac705dc05f81298e7e021a009ce4708b638c405180630a9232a46e884bb0bea0e1c66b850718e610fc22280130252337c97887ff0e8a217c3c586190ac2158c2b286a30d4e211266fc58511063902654c4bb0bea286c639c813101e1ff443483e90c3216143568e412656383a23ec3871436035c23e44c38986130487f4c6381824b6206fc5150a26037a553c0dd053d28e61d380a31cf228e42378e350a9244043f28801154e19ac6fd4aa7814638d4553886b0a9215ea553c3d71a1928e6017846f1c69220e2ab926290d7159c6cf44618b2a16da1d3c07f014607340ea84711ae635ac0d48063074e35f4553886b147211846b3854b005e44043f187ed0ebe022c0bf88831ac528e66b9807f039a07540d48d6f097614442898a39163e05fc9398d630d962c82435c86b101e0b146ad8a1b08b235ba435c0630eae0b2c6b1817f011600bc4354aa788e235cc6b583a71afa0e1c0518aa70fc6318c1658d7300fe07340ea81a9074e35f4051838718c61b2c904835e98c7154c6b182451ab2318c10d803b19d222046b34aa78aa642fc5538d63048a3564631821b004a00ec6af8ce91aaa359c1eb80430ace08842a592d12201318e2ca85530dfa0754162863f062a30862db826b04792a9e03f81cd03aa06a46b58d730596220a50dc4bb1af5220e365880f21a20d7422c8d6f09764bc46bd858d1ab60c146ac43a7814614542898547110635bc23086051ace114c017910100361f9c42c83a71ac6209e2ad8826910716141c392f121a21f8c8ab886b88da359a413c2cb0435)) (q (ReplayFast.packedGroup 6 0x141c28984df08f20e4421c91330d46362c10982af002b20ec8d0917f0c420a140b88175002a139c40b40f78c2245fc07b82a30eeb05ec8a88d26888733b41eb80d510450b6e2fe828508860b6c32791a28c23034c06887751b3a18446c547758a2a144c06580d308a63672351c5150a2617d42fb8d9d2266362a06ac56719da001c2b38d8f0ef636b43ba86a307ae00ac06a82a30a46051c2ad846908b20e6c4358d9d0fda034c3b580f702f6454499847758ace363c3ba877b81aa0ad4003477588da36b23b4c03107361f8c3d780d1050a49d48bf47458e9a1d9239cc7e70acb21642d540d58ace363c06a934919da001c0148d9d01a61d1206ac5670aca363c2b180d50e7236623a2c1470ace148c2958aeb01f61a8c3b4846d10da4bd46d647398ace148c2af85150a2e0eec6c58ced078a0f6c068814722fe1a8a2b1c0ed0ac51a9e85f874a8c3f010c2bd878f043d17ce037823e88ef1d543fb445f8aaa43b20c4c5dd0d3e16ea05ec5130a2e44aa003c5630146001c23b81890be635f42398d67017a152c22f8d6f0ab6035401a85130a2e44ac6b5858504360e241628d5b042617f43c587eb10de33a22f9c4731ace02f42a5845f1ade0e242ad80d5255a1b2416285bb0b7a356c2ee8581042617f491485788313028c2b18477000e004c37a87030cfa360c6af866b0a92035401a84df0a2214542898517225635ac1c3861f1afa1a9c18d81a5013201bc6ac84671ace02f46468a9518be326c1ca81eb031212bc3f1877b140e037c40d81250bea17cc24146a79afa360c37e86f51ac61b4c3558ca28c3f360c6af866b0a92035401a92ad05461a9c0d282cf269235bc2fa85030b7617742bbc61f264615da353c6fd0dea14440e681d50a26141404c86cf00de358c1c0831714d1158e235800688ef001c009846b1a45037e10885471b49001e37e86f5000e11dc9a08477000e004c06f85631a82352c35492971aa1158e0ed870305c600e437a81cd219e1ce429b86a700720b242b1473980721bd40e690cf23de0b24353c3810d4e3a2c73c86af1c451a9e39c86a90d5a352c3538e208e73350473b86ab1c321a9e164819f06bd037e23b8039000e004c05186f50e06433c33e80df1cf237ec3358dfb03b61c0c1718d9f17d20b4c6ea866981ba0b0c8ec926281bf1bd43818039219e19f405181db01be0b248f785450a6e157417185631aa234dc6938ce52642159c021886f1a5a19ac9688be88ac71bf40ea819f06be0d7413891d721c600840bbc29d0631037e37a87030072433c33e80a30cd2158c35380df0e8a1ce470b8e7102ee1dd239cc5130a2e12ec39c912b1c251ce605187070dea1f047458e5d26ae1ce46e347c18cd61dd6159811b170d1d166f48df70e8a12ec6f940df81be046c29b91ee8e8b380c05187070dea4d5c6d887398bde091c2f28b2a8d4f073437a83810a262c846638c470d4e37a4197811b17211a9e0ed87030a260bb41718bdc8ac7073437a83810072433c28985630d4e2aa46638c47066a1ce46f446a78ac6073437a83810072433c3538e031bd2091c6d8873f80de0262353c5110d4e138c6268ccd066a1ce63358e228d4f076c3818a7b156a0bb41718a5a8cd314440e681d50a26354469681ad0cd6333466384e31569186617885fb8292451c1bb45319cb612ec7364477800e004c05186fd0dea145428985171a4603546be8d730a8e11dc6c186d10d5244ac6b583870b0a22e445d8c97097635bc8998d5b0bee14c442f90b11abd16262c48ab28ac714442898563148111de0038d7d0026348c01a8d730dfa1bd428881cd03aa144c9a68b750596356c18a81ab1ac61b5c3578c1305fa3564037823b04d2438a166c11b012d001e0098513000e348c9568a2f1ad60b3423b85fb1b06028c37e86f5039a075438182bd0356358c18b8d5f0702341a2fdc0a31b0615246ac858d04220e1c06a81db0dea14443818d5b0bee21044008d5505c2357c33e866b05a615ec2bb842717c111de28980131a4628bc6b582cd1ab24ab401a8d730aae1bf40e681d516ea0b2c6ad83190356358c17e8477257a14e429f80990a2a144c28b801d004244f42298d691ade0ffc25d8c0a88ef004c69183a784ea025a166d2ad006a155c37e81d50b2a01bc12083a7062a0b1416643a78b2a01bc120925706960d242db826f21c50b362ca86fd0dea07340ea81ab0daa438c13a85b6800f155c37e86f503aa4cac003859511064a5c18a86d51841001e003846f08ed001e99580a30a260e0c2a583d324da0e9c9568a2f000e001401582a3059a0b0c2fd8e551b7e21ac70c8e791baa16342fb82fd0f1917ee2a5861908b605dc1ca87e3101e17ec33585f51a5e37ca30ccd1f0a960e543f487e510be200486e4477a656075437e831701461bd43818db71c6a34dc70792ad059a0b0c723867d0daa37446f686ad05fa19ac60d43a7a656028c28983a707a649b43f187e90fca4ab4517880f10be200415182cd058611dc4358dfb1cf219ac5b444778a9611dc22d85fb02ee19ac2fa86210d5a37a22fdce5d1ce2286c6f244778a962da42958567234236b2009c013264e11da2c5c24502fe022a23bc01326ae028c23b85470b1603546ac82110b0e17ec22a846908ce35bc6c18d6707121d122fdc58b00264d5c6ac8477014635cc03f81cd03aa) (q (ReplayFast.packedGroup 6 0x432e09e82e2a1730f5478150999e0642441e59098a1630d3436b50af8ad24c6a715c0e51c55222e0ab888b24852e4e0dd8184971b1efc16c4917971a245c2118b92a11727c460e82f718bd422625c845509253bf648d82e912193be66128bb905d627da449c71b11253bb67768ef9118a0ba44634ef985de0bd44854eed923e2e1c17388d49d0b3a145c38b6705de26fa742ce8505ea0ba44e84e8597ca0b9c5124e7f93d60bd4627401594ee00546224e7985824c0273ad0611db60f5c825489383de224a6ecc06d1bb139be2d38c609ccf05ac18c4e63a262017272cc64921d234123c7c56726061e3c2bc4e539876108c6244e5183de39361bb8e419aae19d26ccc6fb0de6366271dcefd1e0a0f2477a4e31809e123c1e04e2b860e0a7a70ec7710f7e21d416c8149055e19c270cc74b00ad383e38786170ce137fe324812321fd36f66de8adb05ca2bf26ecc1910121374e03681910131374658482f715dd371e17689909b8b1bcc38086390cf9370e18582409b7b0ba41798acc9b7305240dd81809b6f037414e4dad834a025a6d3c0d9023d369628180969b470f441eb908a9b3b463488b88249b37459c02b4d9989fa1b426cbc0e308a5364e32486749b1f44c44374d8b8fd60f82576c61705e6411256fcadf06660c745764adf95be0c9c57f4d8780de02526c1cb1915c60c8c5784d7b81c20a726bcc3172372059c04c4d7380560f5c02193031adf1a9c02b4d5b83f6069a6acc56707a615e44248851217e1fac865839a9aab17dc06882869aa74c741cd4d4781a2111269bc077047d11f6109847c95d7152c5754d2f8b2e0fe2693c54925e9162e030858a9a47151c7374d138a8e4c12683c1eb250534160f69102911b0dbc446495587aa2552441c1eb1105110e2a584429a030dac8874ced805e4402672c54725d5337e1b38d5299bb04e41714cdb866a46f266bc1e9239133561c19156904b1c844124cd38e524592666c5132171003e0078da2998b0d64654c35f02be0c621f0c54b07c131ce6018c0188463002631c0372361308626683f8983707ec8574c1389f2304a16cc64905b1304e2238c0b82c213625c8c7010df6184c8c24b69809e0ef2590c1cf038e06a2554c59707f52a662b583be947301340f04a1b9436253420f8c7e943710a420d894693af275c2148427129d275e4a6842b1931255e4ab89d712aa0f3477849d793ae255e1ea895693af2554776495787b20f3c844495587a60f1c77c49418c160a7a45dc517015a0782448c1ef0291220e271851e910307a40f981ef118121b625d8a1b09da21ae4158812908b07dc0f78a209047167c03d84fb07f1205e2e885428fff14840e281c909b61bec3cb47f983d61c8490e47c18de61bec368477b8d220a241a58315039e0b723bac1fd07011a8e4aa842112c118460f491ea8a5b0bb41758a2088f71c6456944458bee0a12221c3c92351110628a851309c6321a204c5151519101e3038642872314e411e417595a6206443840678aa6453c365853f0b6d005638c91b6801f001c07b83911b2e0f240ba854b07361f9440087e910be1fb43b580151b3a03540338d9f08d236b40078da7080e0adc6c986cf2589101e2fa85110811003e00a8d9d01ee0e446cb83c902ea152c1cd87e300ce367c2348dad0bea101c6cd87ef070a03542c2883f001e0ffc425440781ee0e1406a9357264e361c06f8da680cf03dc1c88d97079205d42a5839b0fda1d7c3f1880f21a200546ce861119aa144c28b80671b364d5c1fa93272256361c02f8da71a4e092487a40678a22141c289851709761104648844518fa316429685f9095e12b41f48a01192a019c0f88719080d0e4600a8d9d08da36b42fa854908ce367c07b838501aa144c28b83911b364d5c05e8d871a4e08441f993270b02369c12491068723144c28b83ff097631f200ac01508ae365a00ac443078a03dc1c2854b02ea0e6c3f4885f0fda1dac3f187af0a2a144c1c891331b16084c21c861119aa141c22a84591b3e36b415785f70029110e07b84571b2e152c0ba83c908ae365c28a8513072244cc6c586110a2211646d682af0bee45fc8d0814108f50b6e010801b012105d60188006828700a495940f781ee15246d6854b08da365a07bcced000e1dec07b84571b3a119c1c581751b5a1a8c6768007005200ec2ae86111b32367c1ed8143268e1d8c6cd880f1a5d05d623680f68287184407d82a3043503de07b8d9d08b203dc6ce8d97070633b444087e910be1fb43f183d7000e00a40ba84551b3d03de6cb8ced000e184407b8d8b05b6050c6d642db88d2365c1c18ced11021f8c06a80f71b16084c2fe883f0b02145c40785131b3e286c1f98d9a81ef365c1c18ced11021f9440087e9105a1fb43af82db0ab60b1430380f708d2110c6cf86430d3e13b425d8d9b26ae361c3ba91510d96349c4318da68eeb4d5c37e86f503aa144c28b86d7062e164c14f802107f503de67680071b2e0f5c1c188810fda1dac3ba855b0fca200401480f301ee367c3e08d9302f24d3469347c199da0f5c06a86cd1046454a3bac55b0c2200a407e84690eea367a16dcdad19da001c16d877b828e363a16dcd9719da0f5c003861122fe0ad46c74143870622043f1880f0f5e0f5c1578aeb22fe050c16d41759b5a1dac3d78d97070618440768cd50a2a) (ReplayFast.packedGroup 6 0xbdc19a897e88934e7c37d86f3265a1844947827504d209c49cf84df089203240fd926d272e1c0418d834b22e24e543ea87a7214e2d5c60a8cab1646089499e526d8df61bcc9764449a51e09d42ea85d1042e11242a1461184ea09a4138939f251e4ea431f861097fb07dc0f789f48c234d44876807f0df61bcc380926d0da61b4498c831b0696137c54c895726ae4e543ee877f22e22a0c3088bfca75318fc063939f24da1bcc37d86d10da60d2c9b053979862109c6195395930a29a438d8bae8a5b14b49ca82f7139d4d8627b9360a51f4e7c9474dd19ba2265a521c3730fba1f543bf93970f8e1c6c5218dbb0c22055c5fd53618e1217442ea911b219e104c04c8e3100364d82224c62d08914e9e38f837aa74b108462a4c1185da0bdc4e44b9b82ae05545cd4a8798222a1a5dacbb908422ed2881c3550df61bcc8814bdf97be0bac50f53a38de61c049a253a187963d7a870c3d52011307e87093a1084e108460f53a1984a106c61d50e1989243846114449a4ea0af422484b8a73f09d42c7939d842e16e2573cc311866109c60e4a6595ce299418f8a3a8bd31c7c2f453458c6a19f2574c33506422ba2573c33506422b9a934cb45044a2ff28b7d18724d245ba594c1c703ae0322540c151268a044404c4a69930a2a04594932114d2492c8a68cc8965329649ca924b066a364c4d14a8186e60dec38f8b2894872a0452f8a4323a628ca9cdcc03044a2d3223fc64708fd2ca6558833516514e662b985e8930b4da40f781e91309112e22584b894b329641758988a72f1dfc54a8c11030d4e562968be0a72713949215267a4ce327a9c8ca2905d62fa2180c923127506ee16c81bb06014e3e27b86d0a71b24ec19f890c8097012c1105389823606ba44bc70f112d248e9c488df065a248a9c5c4fd0da913d627a91c4a6f71c6c9bd538986460ce446e53878c2e1c3c0f982f310ee4dfe6ab8ad2a49b07bc0f288de94e713845394efd833608324a2d37f13c124e64a28efd12720bd44644efd85e20bcc46a4945970e243417b88c4921f243c77e8938921f243c17982ed1215243e9268b868a83243c2a08944a70b286c49e531b85124c6c18a4d25885a30ca48fc91f1a4a0bdc177891a923f24e446a82eb123d23669c28333067223629c2c8ef066224629c1c1c50a4136e60f280f31b714e061d88050a6ff0bd45b651cf8df61bcc8e7537d835a11ac0d3497b92fa0bb44bd537b8e1e31324f9d37b13e627d29bdc427083a282a89dc4e722754de609082e2848701dc121537784f62f0a1bbc71b06ed4dc61c69370a6eb138c6174b9381e62e4a9b9c56b07854b5696a84dca6e30e3c29e936f815a104a9b6c7190e363122726c71b1c9944be4e882ed13d5264e89789929ca31c6c728527385ea49ca9b5cca109ce2a4a9b4c1f703d607c44be527b99ba49ea121c599048539fe73f8b72a6cf15ac1dd53518a664d429b2c01d002e42f402842ab855640629b1d0451f120abc808536182da22ea9afca7b09c6311a3dcc7b90fad4d764f481e514e926e617b82f313714d6e2a592d8a6b30bcc5dd5357986630c42108c2aa6a314d42ed4c1182ae055460850978c7a1f02576c54f25b115061998aec8a7b14f42a0508fa12e0f2c84753478c0e454a9a2c7090e0e4d06036806b03c14cce2cc823ea66301dc0f052d1a1764b44011532d8da20b2c36b5327857a0c62991c18b01314c8614492772637073c1705319802e007404c50f18c7e43c2982c2bd06bd4a4e27992929a0f13845c046e38c2e1c64371404989ce012468353018b3208f297ac81d0fb94bce31687c0a57f4afc33a49f3884227ca871c03521c548a627c9228a5e30bbc0f887191c3a0cbc3ec88249c3b048c3248e1ca5db18fc36952eb885223ea969c1510206044494352d182060542966c53b0a7e176a965c1c70a414b161118318a57b0bc45c351038c7e440a69bc3131a6e0c52934c167047d2e3638980f309ce2e4a3c1cb8d0f05385617b92690c2e3852939c70f24e54ae60d186d0a4e707ac93945418a82176a8d0c0f323414ace019811ea547163c2db529f82be0d241448314a51f18fc6cc52838b3217ca93ac6fb0de649243695273867e49ca5c9c1e50a3e20dc41a87710ef22e4c0a4527389ce185c371c6e30a3d49b637d86f306aa1b4a924c58f0b71205e2ea8816a47b0a4418a4add85d62b722fdc2f10bf528c619f8a30a4531134605522182d60d6a2fdc1ef0bf5112637d8701089218bc309521d8ae619da2fdc0f3066217ea8f5c6f30e0218a433e51e995de0bac5674d93a59a4a8a36ec193013119de1768d928ce719dc36e867291f723ec20d88f68dc720dc41a887510ce19c4371915ca3b3318420d8c84a27744ec94a51c9a3920bdc179898ea393265417a8ac2a3670ce451d51a389f647128d0d2bf0ce144ce2859132a2ff2d342118b48a2cb115426e51578256120a8a7c6cf10fd44ce1b2923c88ef11dc02b5131868e0d4414f512f85ee0bac5f2511783f622ea887c64f0909441e27383391b39440e28186d4a203048c16c473b80ae1d3439d50ff865246ca87ec0f30edf07943b78148a1eb13cc26d50f186aa1b52874c0d9027d438620e8c38a1bb19241778674a1b703940f050cf815a01b403888bb1c62104a355c6af0d56417a43dc4470971052e0a5887b0ce1))))) (q (q (q (ReplayFast.packedGroup 6 0x6262748189085d4ee603880949b57143c28485e51a9f10bc404882d1a9d13ae68e8e830a8a13ac2ab83950fc636ac7274e6ba7624eea727c7e30fca1fbc40283a9277639ac9dc8e4ea777143c28485e5085d4ece285850d0a124eca9dcc48925f54ece63584a719694bee286850918ae129c6444d45a76210ba1f2c50f0a160f92275cd1d1d06151428585091a224ee4739886f27661fa405d80c1105a351497d84eaa7731514741802b2282115473253b78fc60e528a0c39b2282381a9d9c50f0a1210c49d8d14707293a0e74183d507a63442741ce3907b233ea703c5f50a16143421f486b8a1614342fa8d4f10d610fa6a7c50b0a12353a6d5c5f50a161434407843e9a9f1aa42744d1d9a9e34726c0c55d0745353e7418e07276236040a38029276e353c406875500b2010c6d54e8980d601c43cb4e458a1e142c2c283e29a9f4ecc72293b70a1e142c2868509085e10c42ee85e5017603047448d4f0aaa117c04b85bb0b72129c3468c91182632221d4c50f0a1a0ea21f2c06307c94ede68e83d91d054ec69d993b0a76b201c42653b39a3a3a0c70383e1008236aa9d8c46f1c8917f62fe8284a75f009c02b40418ace010c3f18041217e491a9d6c03b0aba086a885c5cf2216495a5c5c42d084a2e2a3c1c0cf019a03443c15385a70a316c2118c54a6ff4c04984cda90f2d4a06279887ea48b0db432b870aa01301ec984500786aa1b6232ac6550cf93afe803900907a23afa306c30d2489182630686090e1510de21b9147900e1f9a6c2c6030c021c2a4b2c1f30e364dfc1bd49278d220c622fcc337175d178e4b28323124d12f639081f706f61f6443a86470cea04948a3857305ee191c39081f70a120d8421085e3024e0dec3ec87d50ee2206c421889125224a042fc84bd01a601146c2514785ee451a864c7d910364a4421192e12192212a9d5c6530ca2150a9d4c1f305d6486c68252e58c8e19d2877d30721de4b929d2c7d92229451e937914722294e8e13b9369816e17649b486daa73f0d3c3ba5397a28e4e9a6a4c71905e6352423d45c78e461b42262c2f72229120e2e383670a161f643ee87d51036337c42184c5090501760fd8d5b00b71b3c0d4400180ba000402d539585964d329bdc34923714dc61dd936726db15b43855369a2be09929b0c04d07793586098815096f715cc33a4ac596da2b14577833316152db66b08b6d066e2dea6b0c32f067a30a2564c68301f116d629985b495832b046b08ac89c8339041bd525d8c6619f20dec5030db106de37d86ef0bdd03fe31f86d881f30c7c112871f0b8603e412d81b7037a497207cc7a90f4e1f243ea830303664532002c0ff000a03e29aec71d0e2631429a3ca75189a13946215337997e332c2728aaa879b0f3482483c720a101560148054a63f1c649bd524d83da4932985c2c5268d4bb638b936ca5a70b0c99b50f58d1e43d2880c2ef220148a63499228a3471a3c8d1528f8cc2432a928c34d24a1434e1c690d28f1b084c3c652838e32147a93ac5ab192b43ec1ca40a5814a3252936cb0d1626108458a4a3d95e228f451a50a7a4da429c20d8c80a4db429c64c401182f603f40088086a3ef082489a486590ca4e9a5eac123024a2f52532c289230d1206092848094872994521486590ca17a28e9ce9507ae3cf28e8d351249127de4f989f69d373a6c1e48e9ea1370f5c1e5909aa26f07bc98f511ba74a31726d0c0691b41440e4bd8afaa1c3464c985508988d61b52823c20706a245b27f3c0431add398e2aa924898ef01840bd808697fb42ec8c44bf186a2465a5dcc02b21812e6e2fa862095d3174488d936e95c33ea41ea8eac950f2a1c75f83d31d852a1e1ec90e095032a0477383d31dbd2a061ec83d520d5272e17689ca8137102c04d4a6990de00ac7314a67808a010c7f34a5f80624302044c587049201848fb80889487290c53a4a5994be29b4577832917d526164c28a668a7b0bdc50144499b262652099d103274609a413a8a590a7a11240998a8694872fc41948af882674a3c134827514b214f4224820104e24e7c37d86f3265a12bc26f9319150204cc9b9813114d201fc9a890ed12ae13dc5219356950f08040648b2925a5290e52f8a7d03d2290c570871f1b762a1c1768b9a95c331dc1768bb894bf297c19a832115c1297e519831f14bd29a61a586fb250635e4534811122f529669cf86fb0de64cb457484af273e29645fe8ae89b8f04548bd4cab842a008a5fec201015a4d8489b4ae984ea09a49b8844894b31bec379834b25d91126224826904ea02b49a88a5904ea18fc574927494b311240eb80a9015a129c52c4ba585de2e92591cd931b8e268a534c34b062d29669cf8a99251e1bec37987010c7e422436843cd87a60f3482346118c222962224c44914d218fc574c35506960c6c13a826904e24e7c37d86f30da2137c57484f706360d2c1aa8a67186230d461987170a3e20cc3e38af1167a29bc5f68c2f044a4742574c6f30df64e7c36884df04d209d413884f70e024e543ea87c722e22c4c6488c0323a62d32534d39f24d9299e9b4935c947b0c8419a8ae28893129c224497f86522fb24bdcae9147a0c7c533461185ee25ea224c611251e09d4138939f0df61bcc224897f09be4cb24bfcc1d0e0203240fd8c5b17fa1c848b8918d107a1f7c534837b1ba2) (ReplayFast.packedGroup 6 0x81443f91ad00061854374850b037206fc370850d09ee25746208a13276612a4029814b197113de2908205038a21fc8d680030c2a1ba40dc81bf0dc2143427b92fb185a27fc02984a9191a052e17b814a89ef21fc00186150dd206e40df86e10a1a24cc46784a70952116449f896321ca4a2417b85e309ed1ffe285850d18820bdc50947fb837e1b842868b7f185a17ec4ff466f86f6355c3374693815a07740eb85070e161a4c1c683b7075a000c28484cd0aa617bc4eb8c5a8d27124c26884108c9b2f7c62444f782960f6472844dd8baa0edc20b43eb871e154c1f5416582ca008a206c1d1081a1372274c2ef1cb110fe1d785d5082d0f8e0eb84928753135426b86fb245d06260b5864c80071ffc1d4850f0a1a1424001818907c63294657844709ee4c4a1f1c80b0936126421f83a9092e062434981890ffe21ec00183a90a121bec26a84f7193906263ff83a90312143c285850d0a1232d46538497093612646378a17198213a43cb85cf197e10ac3fd896704e2310a001c7ff0752062421f850f0a16142440584970006329c637849b0932285c66084e9082612241f144e98a12142c2878ca7015a259c215805309d232fa1f1c5090a16143c65388bd0dc2104c3cb848d0df6205c865861317ae09e486e90e72201000e40583e3087e0ea440580030d2710441c68692800710fc1d4880b0d3e062468e850b0df6173c22384d51cae39942338e071c724a8c0018e7c9017143428487ff191113ce39384f28fff12543ff84f10a16143464347ff892a142c2868c870752202c91887fe9017125440744f389e64e0c87a469388221e5c24483b703a21374266c6930d2e150a1e3c5cf0f2d0ea6408849510220ea41c781890a1e142c28488131c72324463f83ef0936126424b844708f2280c64d8c5b1cca03b4266880b078e04dc1778e4b1786123417148138312204c22b8e649027143c28483a9031239cc63f850b19220fb46708811071e10fc68e850710d6277473e48118a1214346448189075221fc404c6e903721b842868c2d095212ac646880913fd203e287850d18f5202e37481b9037e1b8495f480985ee3902403c49718dd200e2a88cec8ff71ba40dc86e105ee19d46ab93a68feb02b420b44f58a1a142464443a98752142c2868509191213c464344eb80f20fe2274c4e904e60bdc62144e98dd206e40df86e121d51276380840b09250ea624e83a8899b34742a88189004a45041ea8d10893b34742668e07102a1fa42358189093a43cc6bb44cd899a0624732449d88ce062471c4435857a086a1f1c50f0a12125463f43a98a16142424a8c908313062468e83a907c617942878509102610bc405885119f6348c2b38d948313119c0c48d1d086a11bc22b8d711cbe17d4703880f10d220ac6fc44358752179468e850f0a1210d41ec8d4e886b34741d4886b1021062668e83a903120f8e2a483d31cd50ea640983e3075110c62c8859309a90fae2c9854287c710fc286850907c60e8c253849719110f8e28492fb0742125462d43a990260ea41f18d1d0a920fac8a0802b1a2d0fae2a48e4f07290f962f5870a87c710fc68e850f0a1a142424e83e507d610c421780bb0bba16e492485810b2610d404b83e301062714545921f151910d628585090a02468c64843e38a92143c2858d3907c643449db43eb8a924ec21f2cd1d0a92143c28485bb0bba35121d4c8131c7e13d41f58d35087e10d440188090fde434441683a91c4a0e3467d80c119b2141c286849d07ca38a42c985b90b7a13a470682451b6a402486f89dd221609bc4a444e98d3e142c28486cf09d238ca21ac8070a1e142421843eb99b210fc28384a709d616e42de872507d610d42e787f5071e28bc666860923960f723fad1a310c6104221ac50f0a16142488e91a3194d0fae2ee850f0a12025c05d84351006434413792591b6a0fac71487f1806a46c21f5c50f0a1601a42c683ea89d7143c28585090b02164c2ca8e291b6a01a41f587fb0fe220141d48e250fea218c8d184ea90c7143c285850d0a1232d41d68ca689d7143c28484ea89eb38fc409843f10c634d49568035115e13d42dc85bd0a020e9a27ac50f0a16160429c85910b1e164c2ca8e291b6a01a41f587fb0fe20ea47128c2109ea4dec6328b0517f61b6c1128b429843025c98c8415077d22be66c850f0a16141c2868509115e31bc6338b0718da27742c8858f0b26165436d87971b6a49a4056806b26f602424eec5b90b7a173c392868f0e1619649864863887e142462d850f0a16218c2c8858f0b26315462c841509ea2712431c50b0b7216f42808c5925262712409c3d3087e0f141ec881319f520ae15a8d26902700ec1d1443f8aba10fa408c4571a11203639585ee8feb1fd4218443f8aae10fa24ec50d0a122c3c580849d162513ae961842e887f10fc2758d1d1d06143c2848e3f101a2044401842f0bca38e2408c53521a2203c7228e2913ba204a406c4eb1a6a13ac71f8d1d1d06142428788110862200c8688e451c5220343af880f087e14d467d88631b6a01ec61088139c0e38ba408c4eb100f030467d47f58176025a21fc4eb1c7213ac0c4cd1d1d0638cc6d58e3f0a1e142c28685090fea38bc2fa843f1022204c402882b03111fd67418e331b5638fc287850b0a124bec2448e2507521fd43f9882d100e)) (q (ReplayFast.packedGroup 6 0x481a49fcb6713a20bc45d649338b3a0c52467c3950ace4c72461c02f073522f62a8854b20c50a1e2fb8286916b152c6ac48af805e22a62a585671aa50fc61f887969147108c506489b8b9e4dca07ac5f7055203d22f8c3d70be20f823cdc79b046122661018d608e8741943a18f4891171a6418c487b8b36133c1fc487980f6167c11f48778c8e2dea439c155065a061a438c4e5111521ae2e783b9082d219611d80b126fd218e17591fe80b70dac0e581d306d20d5c02d8358902b14548f948138c160a8217fc15505fd20462fa80d3136d203e24883c2882b082403884150e121754867480b83f606aa404c99314491e1e1b281230f0d201e501935313f91ffe0e783148ff71c540ab84e51b751ef634a923c8f6f1a448a247b380861e4e2a5875b87ae4b623a1c2491ffd0c9e8428249200906ee19381ba8dd708ec03993308dd313fc43f46e78dce4af450346e785e60bdc4dd46e183de486a349c7150e36328a2fec0d70bf919c63db88528cdf3d943358f688c83164c1fc463793c62e8c1738b6e8c5f43a40f04627805e0e6c91280868893112458c832315c5112619b831f18110f8e1f184488c07153c2a58551214516be29983c08ab30db409a90db0cae0b82286c28b05b9111690081a6850700ec6c0427f9cd23a1a13ec7b50ab2373c71b8cf91bd6159c02182d304421e4c3d9827d04fe0a0414180d10bee359494b8e4284ff09fc6f585591b9e0a8c154934d1c8509f613f8a2d1b661ed471b85670ab2373c6f582d319f2010c11087930f6609f417e8e0b272a390c154844484ff1ed471b85670ab2373c6f582d319f2010c11087950a1a083c1b68d3325c64b6c2d7827d0e860e1c4518e27044a4a946d9427d8f6a38dc2ac8dcf1bd633e413e827f01a2359494b8e430cd615241ec80f48b5f34cc96d92e30f6a38dc2b385591b9e37ac1698cf9008608843ca820f06d61bdc1b6870511521d0c0688d65252e390c33e866b173d15662ac8dea8a1b1ed437f836b0dee0db41b783691bd614342ac8dcf05a62cc455b831f1c1616bc99582c9252e0d6495c83568b5f33e46f581d903960db41b78d6502a2051c4d345598f6a0dac1b689ab043a29248be8e2d25b6390c6b2838901a600b415a8cf90a1f083c0218147236914366f587b503b20dac0e5836d06de0da45978b3905a60bac6e789a922fa0542285c2eb134113de5688af105da2c5a23dc5670af10f8e1b88b22871f07bc0f988d0850b10a43ec887510361dc417b842d0e324a4409292e508f649bc2a480452191087e2c385ae81eb159c169857b109242fc3d78221001a0a1205ecd0d01ea001c01483e3071e028c06a84f7017a39546cf8dfb070e083c0a380590e961d5485f873710a6087c0348d2304aa36fc92c8e7681eb001c01483e3071e158c27b81df039a350406480c10a1a4eb415180571bf645e43a58751028e226446187671136142c07a450d9a8203041f180a309ee4d6c71a450b81021cda27bc0a307b2343224ec0fb0e8a0162207c75b01f51036913886e87c7010c6cf43a999da467c5cd438f81a603446ea93491cc106ee174827b0c921a0c0dd88711c1d06ee3de87c7037506fe31b86270a85052e1b785d70e15000e00184950296203a001c14b0a1e14242868ca5092e000a0b2c16902c9000e284850f0296319c741846d000506e616283148297000c0a5867b093a103c20686f30dde1bc437481b9037e1b842868509191222d430a84590936304c1d4838f07c60fb41db86410a8512760a587350e621cb4286849510124bec64685731915103e0a5840f093a13dc39a849509561ffa27bc5090a16103c24e850d196a126c50b82ef251e2f5a24ec50b0a1a142427b8cb5100e13dc207814b0a161424301855919861ca43928c43093a32fa2acc603081e18bc43e87df10e21ef427b814b0dde142c0dc81bf0a1219bc621855906ed19be0a5850b0a121ccc65f85a7163d180e207862f10f2218427b814b0006185437586e70a1606e40df86e10a12180c9cc8cbe8c071c943998cc30c06310a317c0030c2a1ba437086708c071bbc438887310fa1ef443387df0d62156643b831b06720c8c5c78aa3181e42b494f827905b22f5a27bc40f02961bac28581b90a1a1cc439a8495188232dc24e84a718d615cc432449d8006185437481b90dc21794337440f8296103c285850d0a1232d43968cb8881f12540a580030a16142433d8cc0881b052c00186150c0e1034207872d0e4e1cd424a849c89eb13d417b82ed139913d64f382ef1751127637886e90a1606e4370850d1976310465c849d1c3e14342858c410ffe0bb48ed8bd2893b142c286831b06720c8c55090ad1819103e284840d0a16052c37886f3000618142868cb5071e0eb4236850b0a123a0c637440d800618140a586ef09ee302c001850d0c5e103439a849509561fec546440d8a1a142464480030c4e18bc30a86e9037206fc370850909360f8e5488a031706326c17a91a0875310442068796871f0f8c20b414b89ee052c284850b192213d41c7844707510e3e27a814b071e0744207922d0d250e3e1f684f50296000c26e849d0df6180c20b83ad071e000c28485430ab23a0c62d449d89ea141c22384d9039e074c24e870b091a105a2f1c4cd0a860fb426d44f589ea052e0a584f788d2000a0a5c4950a42) (ReplayFast.packedGroup 6 0x327408d8b83067a34ee710819f0026352a694c5130a2e34a42108c7d09c22ce46424d298a22144c59c915889834cfc50041738a22144c5458e11152103e626f81cd03aa144c6b481a91516384426f81d5039a35a40d48e4b000e1c1c0ef85110a2a144c28b8b1319223264548817d02f634c472793251ad61b2c69d8d510976130469f934908a634a401082af17060d4493b8c3102e6300c07c82651699393e00384df03aa07346b481a90a222a440bd8c991a9617940514e4b8a22144c724cd7d1bbb327464884e5152135f672c8a9709c22a3a6b4cd691bba35f2722c5131ca9377637e86f509be39226becd691bba39146be4ddd9ad2144c03f84df0e0e077c28881cd03aa392c9a48e4f22b2394489c8c9d162632442728681152206ac18d8ddd17062a8c6208c31180603e43e68b4d044609926eec2a3269a3772728c5110a26137c6b48e4b1c9e39448ac4ddd9bba0abc7454e518a26145c72d84e11ca1396e28b8e3e9cb3138c2738c969caf14442898d079a0e2e22727c6fd0dea11643684e4b9ad2144c28b912b09be1bf437a8e4f1c96396a72ace111515393e6b48e4f0a22144c28b84bb19263244728c42118f9393e26f86fd0dea39b4725ce451c931b449ca86d6953714442898a9a9c8b14442898517227245645888e438b4e38fe2108c8496232c442708b189ad3137c37e86f50b7635a436a8e3f1c830d549564b7d97062e142108b7c9c7f35a426f92f90a2614546b5845308f2117c2578a8b012e1bf42dd86f50daa168c28b807f0a22001c4038e111626326454880f3170609c4134834b26ae2d3492a8c029c23108454984e3192535ae29f85370b7135a62dd851309be14540e681d50aa61b2c2dc81ab0a7214fc97c931908a644f426f81cd03aa06ac2898517225635ac71f8d691c2239240be8d8c9c7f137c0e681d503560ffc545c5110a26145c63e8c7f09c62a2a70bc5110a26324454884bb02fa385a6b5c1d509be07340d585110a2e35ac709817d1c732a445458421152538de2aa85b89a6b011407b4441802e4bf2204c441081126de04f91f0899f133c4db4b7b8c9e455a31ccb7b26360b843778d3487cb17b41f241b9859606e2314c6390c52150a408c2b5028e2042683cd07170538d612d86e523bd38ce1e089569c5f049430c4a39809e28e25f8c72917e138b651783f90b361b5a714c1f922f6069a27dc1fd0e520d4c0b08ccd09f647d2713c0b5004530b60478d5a90170d246164463a23a44ac34b8071006e318c04a912909f2202c2318c0a9c4b01c401b80950aaa387e2c98d168aff01b4991457d8e021bcc33e45238afe148c2be46318ad64db21c5c38b0c6106fe1c581be8bc70e2c2f144cd871613320b2c38b02c911161c584449c3b0e2c9024e1587164802707c38b27551ace1c586b297fb0e2c5fe4cab871632aa706c38b26c9382e1c5927a9c0f0e2c96848178716205a5c8c38b172137fe1c5928682170e2c0854dfb8716444a5aec38b16b937e61c591949bd70e2c8c24dd5871645d26e7c38b224d36fe1c5911e9b6b0e2c85e4db3871642ea09bc38b026d008e1c580228a870e2c2a147f989c61fe23c6c0d10bee1e326d5c02f072d30860e98c209ae307ac6b8404983d6012202dd2ad00b521de38b88769b3f1a3c9c74d9594364e12407c56d101d21ae05a886a871f07dc1c7450d826a14326c7c72126b929961a58a648c1b01bc30643f18ba20fc26c0c38b231d35de1b28dfe802300b40084d718e2644ea574c2e91c39184657487f486e30dc43084d658e3648726acc3c525d5355e38a8e14971b0cfc5c6489385ee224a682c2ef1a09353e05a93808cef1c6c33b4d4582b2450a6a0c0ad0f2d1ff63fe8da09a73129c2824d35838e0e02699c63f200d349e49383569a3b075c1324d1784ea16e2688c5d304c92dee37c86f106862dec18a4d0d8716470c04792008f9b0564344830304a21e8c3e64d09a4ce326a67dc59d0be519ee33c867b0e1533e6294873899c3194c2b74cd98062034c93f839a9987330c76f83d120d5330e1e583c91dcd33060f79397112131ae2a8839a915b07ec9be438b871631ac4564cbf8e5619f265dc723268932e637d86d4996f0f5c8054cb58cae0b8a653c3450ee932960158568991b1be436a44e98e2e13a2637c1ef274d31b67778ef707923c021c6c4fd10fd0e2e1c5838d07b931ae1c5838d12ad319e281847898cb1c9c8d648838e32220a621c125112131061a4923689d315cc2744c2d85120b3a3fdc3390ff506160f48157030930860ea870a8f63195c16f404b85a617f43d887910095303e3f18cec981b057c18840498e2601223ffc28905be0b7437c87fe97f701041f04bd38a9e09242d690fb10dd15a66c78058809715a40254ba98cfa2e7e37c86d2971f07249be41c1865607025bdc1c507012d0e17a928c967307f41a9916c9663067c23c4b2f823611e2591c1cf038e06aa58fc5cf08212c161e8908695c740f479d83a98aa20ea255bd355112a03948724aa383fa0d3c0d548979f6a40b415790a08f8707c444b87c322012a862a985b894271b1435d870a93bb451c21949d1891211e24e6c72324b926de26884789353163c2c8870a934f0cd447749638a6a4ad249fc93f12c60bac1738b7287e302c41f846318c4a18c42a14963937e0b944f5495d8e52))) (q (q (ReplayFast.packedGroup 6 0x5c91944bb918e0b944644483801e001c15a80a3054610249d68e4717f6347a204c01308d202f2200c2af23390e5e87987e30f5e03442fb8d470aa243cc09587e905de4a721bbc377006200ac67443779ace00a467e427b85a617f2137c031110a1f820f9c2e71755075601880fd22960e5a0b8c8ef11ce1384474412ba1e600c4442409f83de38ba009c4df0dfa076c28881d50e06144c0b88c9100262e0c0958439269207cc18d809f24ee34c45f8863f0812300c5488c3104f609bc1708c9b178612c41758a0284f7144437a870304f619f464d427b83d214442898c910d120d8c28b8c7f0a2a322428386470e360ddc3ee87d50fa6210c20084ca84df076c288870305da0b845e141f389be07340ea81f31962392a0f9c6fd0dea465a07cc2eb1785027e0b8851100262e0c58980f909be07340ea8e4b023631040d581a9063601fc2888c030a26324438386f50bde168c3e68225013d04ae0b8851100262e0c58980f909be076c0e681d50e0604ac2ab81f31c9616f408d8aa3188216540d58c3118060af416582e1197e09ac5e18c9b169a0bb41128db083e705c428880131706137c37e86f5232e04ac0b8851100262e0c07c84df0e0e1bf438186cb26560af43098df908f20a0c1ed856e825705c428880131706137c37e86f5265a144428981711922145c0098b8303e644ac29884df039a07547258c9d02361aa40d582cb025507ce26f86fd0dea07340ea81f30dae06b472541f389be1bf437a81cd03aa0b2c16486d10352392a095ce5d097639c2009c01301f21c1c37a85ee813f09ac5a6401382e203e40098553013e04ac13d851104de07cc5e1427b8dfa07549289311063109be0ed870305c107ce2888b1318060c94151827b1b9a1b2c13983588257027c009851102e22c4c37e81db03aa1c0c7258a910d960cec6e6831518060b849bb409f802611c42898515266a027c00985130a2e4c9428881711626392c54886cb0676358c70b8e12813f0a8c26f934e80270a8c26f8013269e392a009c51102e203e4009826f0a221c0c1798cbf1935004e28881710a2a322404f812b1786004c50187032399027e28881710a26324437e86f509be1b54204831b01f207cc5488273186207a404f41f38a2205c42898c910dfa1bd426f86d508120c6c07c83531862027c0f98275129910260ab815915220d34601426f84e630c204fc3610a22145c63f850706e61f7466f81c3013e2d32009c6fd0dea137c36a831b054614440b88013269e2a4204fc09f04de2532009c5150a2205c464481250a2632440798157002634ec87e41718a2613b407c8a8b081234a49a181711536120c1398828890707c409285130e420bc42fd8a35151e0cbc211841b104a238453e84ad152a09bc3238483148905c627684090a2634a49a181251c962a2c07c84df0dfa1bd42888bf10c7e261436a831b10521dbc41287d90fba108c3b88149105e2a3c4a5817119be09bc5a5482f89da2a2c37e8e4b0dea137c31f86d50a262fc441480f908460d2c2718a3514c2238492f826f148920a69ba8a6e8edf392c31f82eb05ee076c3818cbf05c62f1a276cd2901f21bd4381851309da20a4260882f1cae4e7c2e082f70ede18ec65f482f8a260bc413985c0905313b46948b39105220bc373c6e7186a278c17a8b6e905f1bd4381925c9053137c69844ed8a2e20a441784e123b220a428984ed095a1dba417c8290a2613b43b7851718fa106c2568c58905303e441484ad19a120a65a884ed81f209cc07c84df0e0e1bd40e681d50a2613b408d8d31035206ac58885c100fe0c6c41287d70f3e17bc2d1825289db34a438c80f90a26145c41484ed191e13042e08e570c8e04940f8832f1aae209464b8c85090609ac5a948298a2e2c34211827511f113b634f85150e3205bc28985171692321c63e8a0109da30bc5c08647024a07c4414882f065e4bc44498619217e1d5420d8e4d084600a47438d3500ad2d2613584df0dfa1bd40e68b491a96278c92f89d923fa0d348b092590dad352e28b82752672352c6158423125d352e092864703e21c6488a82850906251a5a4c5171692108c13a89029a7f254c270894a96a72d4c2708b4a9a631bf437a90f09a5303e42578cd18a22145c3e8c2751b291dbe93e8ca28b8330bc2708c3683bf09cc5374173895e29f207cc51301f205cc0b78a8b1c961dbc08a8a9b1c22144464c80ed16260cec2e08d290962326c38b85151912191c0b781df0fa209c404b47d18a22144c64881db0a0e1c0c6988cd1068e300c34491330dda2f0c3e8922b2221077e288807f010625340ef81cd019134a628885131922055c64c8b1303be07346188cdb03d21f743bf818100fe020c064894c8edf05cc07c80ed0a22144c6948b1319223264501815703ca1dbc6188cdb066a1f743bf801303011dbe2888d2902e605bc5898e4b01f203b426f86fd17e22a6c2888a031a760cec28a8511191204942898c9102ae1dbc0418271129934ee0ed85110e060b9c1718bc29a5305cc0b78e4482e703e407685110a2605cc6948d3f22b2043c69d8b111b1e13046a5811b1cad352e64781250a26145c71f81f109c20cf430c8c2e9a7716ec0768511162630c489c8c9d066e34ea69fc0f908e2137c07c86fd0dea1b4499586d49a5314446948b1301f203b459c85bb2272) (ReplayFast.packedGroup 6 0x1b1c1bb4cc387ae3caa65bcf5b1d420f5c7b24cb197420ba46134a139e9e284c7a54ca9891a198a64bc2ef13d132461a089ee820707240eb810302a1323e09992a28923013c2484c87a51e12e25f9ca7706522fca642c1f9034d2746335906e83ff06740ff89d1097115de10e8576990704dc5b443c9a132368c77983c91df531f675f8c7d196e3b0263ec3c907963b0a345c5bd0d16150a2b2c5651099050e0a1904298ef41041ec8ed09883383c33e4c3d829a053c0f04a15998628548334c2fa3a63d12607c1051bfd03d6335854901e92f3e36a86f90ade36fa5e6c60b0c1216f25e3c48f07b92e0618b86990a612d4e58d86f919752a3e5d882ef13dd269e4d38a8e91fb23f47a746dd80da1b720a1c14321012d2e75e81471ef12d2661982eb17892c6e31a87230da52c4616793ac960708d4298c2170a612bae2a789dd10dd2b0e0e88a89839206aa536c6f90dde19f24d4ca89135229b2544c337066a2a2255fc19d0326078254dc4972471269e19b89a6951f237c1a0893a951727741f04a39827e078250ad07307ae3b82509c3d71d2d27b6360851293a700dc04a49a9868230a24c9c48f0779252e2a58d529283152c98e88c2923b010c2b392e891ff10a45b848fd8cd63d4a47dc529012923d606380c503c123ce0e881d701d5239e48e894305da24b2463c2e9175522e66de8abf158622de1768b8690d323d447982ed11fd215642a88689167059426c48b183a6072c0d44885884e2212449c4cd09a920264c9912f1011223e61e82eb179d221620d8bcc90ab221442a8b02910b356420f8b1a90d323ec47e485588462c1a422c487053920ee20e841b199520be20e8a9c9057133426d4829912a46fc99a440f805a103c983482582ce058c01144918922485240cc2eb05ee2f1a409c2170b7920466ff80c88fd707248ee47e799520c4a088c1fb0811040e08181111b0118e614483430c711f365ae87659b0209923a6c1d1225242cc2e884168887108446841439f4a41d4774874d0eaa1fb40a1844320d91d3602283d10f99050e77481430fce0ad42369084828700ec2ae87650e9a0e8c1e283db028641d23f3c029028e115c07d80d320f116fe2a485be8f9b051c01480588f1715448d4476f855e351a385c83b229631aa383c691068e1b52381cd7d024d1bf605b90d68deb01dc0f046eb96020fde7378c5c87eb0fdc1fa859b09b1001e0038a388c63001c31843e5800e0f9233dc0070cf518be0038da68c17001c4d44609800e284a2f9c0070c5d16ae00386ea8aef001c409414b800e052a2acc0070ab1158e00389408a53001c9a04515800e1822289c0071b09144600393708a0f001c92244bd800e3402243c0070c15120e00390d28877001c9304409800e494a200c0071bf5038e00380e287cf001c88240d9800e03621bbc0070e15078600381e085af001c3048d9683b700a40608c76839b21e48df40fd8a520f9a07bc2f7097903563038e78817b018c9014013990625442118c9a801f130c1ff843b0fe5001e0038013001e37da009c01308aa02f2051c5510801003e00980bd0a2614442418409000e38242fa84671bda15442d5800f078a11ac1bb8c6b0fd2217c310869f1abe034c3f6876b01fa05bc282400f8dea144428a87030cfa12e2003c4090906004c05e80a3000e003c335846708aa17ca007c00708121c0c37a867d014607342b185ab0906004c05e81db001e051c01489ed1346035416b8e23057a0b846f289d301a20b4c07d80f70eca0f443a6814285af0cd419b89890a0628a206ac5ab08121c0c37a867d0a220734003800f028e27b44228a210e42145450a80290146004c0ed85491022223c07b82e313a60b5c3278487103220cc28f400f801e028c2048d1f0a92035400387030dea19f40e68563042e16ac24181db041e0b8c1f185710a0e0e242fa882b0aee21a441f85810b4a4b2468c45718bee0b4c6a390d5105507362b18013017a1bd428881cd0a260e049cf83510a09158e2d584090906076c37a87030dfa09cc051867d0ac60b8c00793ad170e3a141bb866b0ae615c468f8e4700820e6a37ec4090dea1c0c33e85ab03b61c0c17189b28be7347c7238e7101a62baa2d5c013017a11ac8bc45318f7a150a28bc5f30a6a4542283c5150a2633cc99a8d0a8907120c2048e090a0e37a415b80068a0f120c28985150a0e372c99a8df7081238242fa83890546145c05180d50a9214c42d591511a5a1bf46d882110e0e380c9928df3275a16346f6883f181d1c1e24184091c12035428985150a0e372c99a8df70bea0e2406f82490b0e215468946fd860a086c1ac801904ce08ea2d5c4830a2614542838dcb266a37dc2048e090b5637b400980bd0d9e380c29880a301aa17d41c482a322a234b466a87e301be36c4182821b0032006c98b45ab85464eb2298c409090638242838dcb0a62004c05e86cf1c061a7c29a80a30a26145499a8df7000e15746f6854901aa17d41c485110a26145c1f98df30b0a43cc3f187e7107e216445888b3084216aa298c535002602f42ab855d0a6206942418d2d1bda380c2048e090146152406a87030dea19f428985150a0e372c99a8df70bea0e2428b83f31be633b42c287eb0f1622e430b88b68a63144c00980bd0a221412283c507055e120c2048e088a0f120c2b18d5e89db)) (q (ReplayFast.packedGroup 6 0x10b45c150cba19621e2869c4ff2711359e1b68d66a197499486f50c9929a31fc2128c98a1871c048614ba3882e2a0e38086fb0c26205a53fd11b18b5224e5d18376889b1134449482f94fe2a0c4178aaaa1871bec30950bd953e23ac2118aaaa177154c360860b0b71426658a88f9085a2c4a843c2890625162628c85889c8f0f4c4a04571856a15c21cbc2af072d28c67238a30991f09d4647470b80621c2a72fc695210d332e38b8cca938307ac4e04295826a0a52383c7290e0d016e995805a901f013c407450f8052143a206c02b08192f4e2c38bd28c3307bc30c478386ca1e0a3cdc2490f3535260fb8d489b23488472f4cb183a207240d48e5e9857108c4fe4afd925e30ac6184a4f8ace3f3a19fca3f15f90cce658833f06660ce4527433f96e20cfc53a4cb1955e31341988b9493f30bc44fc4a2399620b949ac49db937a28844ed8d9114452eae17b82ed13a914b62968baa9a8f351c4e7d099137a0b944e7509985d60bc45b249c796be0b9417889c697c7288c1758be281f303e4501509781ca0782843c291062505de010816702ed42162738c60a0f32de462f8bf918c206ec5d95075851e0c42839c1f113c5419e8b285049ae32c2457782ed159d2c9639286d78dae11a47254b1da392268c95e8afc902b16cc3928df91b7e2052574cae90fb12b7e17b8b1c9583267c59282f715f1197632e837694832b7c5604a31948228c457f4b0b865a35c2519ca3316162c1c8838aee9ffb3ff457c502d811a023c011497792ee2652805caf11632441c51a411186be04441ac500783d20dea51fca3f06722cb2023c321008d401637d86d69ffb46cc5934f59820a045c0114977934a0ce44bb4a4186660cc45204f558afa17ba796c5cd037d3cae1f2860b0aa61adc2de4d279a4e0d7a64ac54f192a16b277dc65b0add395e70a8e568c53172c2e686290af93bde84b91cf1bd53bbe28181a89dc3064447a4db18c6236c2554c5ef214a2aa2761c54912393b0676f9037028e3e6a607c9a917d62db40fd8d5b0812045c6074ebf841203220b2c16509ad01f60e7807d1b6929467238a4b066e2942686cd0d03553af618f833514c13a6e046808f1cf13a4674483c29d1715fc61e4e838b6616c42f68e0f18821adc1f244cf899e28ba73ec69b25a939e61b68db50046078407282e09cef0cdc54b4e738e2644fa2bad1c31b4512fe2a584bf0ae937968e19123226a3792738d10b24ae00741e1457f8afe470a737d0d5253530d68b88c35186d35a61b685ed0bd616c46b44e6d86d607822e3c6330b8d39ae5408247150d39a637b87090bdd398673083d907aa4122733c02912393996378931495d70f545754e619da60f4c76c4e5f86b60d7c14483189187009c48e4437886e230a72ec3372375396e4d4815f17d5396623683dc880f0b042034e57904a0d6a4eecf29048e3cea2c6c9dd073101a62c6806897ef153c354927480d301a41ff90c3098529ae2ce823c94bb2fdc5358a5d065629ea72ad04b1e7a09247fa4e519706049c5b74993800e264c0f04cc38496091c7278cc31d21393e12582471e59352e6a5824b048a3ff26a5d04304923fca63ecd4b18fa09241e44e4d857a37da50acd4b0792092c50a4bff8c2e3182535c31f066e29aa224c44917da0cac61b4bf7866a0d041948bf697d72ffc614832b17d5392e39286d297ff0cdc18f8bfe97772eec4fc89c705da2782723c32f06760cf453d4e458b6216cc6df8d669c7f1af42c885bc9c5f31645a08c5b183a497c5fc4bbba5ba0bac17b8bba9b2306ec4e74d89a5ce0002608c2151c0d20666c888191822278a40cc8191b11388e24684109c430d6c993835e9b8701dc6e14e1d85ce2f8270bc2ef05ea2d92694c5131a51384e2d085429c23072c0ec81508ceb1c5c33a4ccb8e321c3c6654e0985ae11e268fc3190d2a347a552cd3506b115fe019857e8b13162427384e1154934d61b5837707ce34d2084c1090045221e86a88869bf71be46fd444b889603aa32cc7250cb20dda539c4e714e5380e0468e1c861b16741864dfb8b42196a4d5c9ab08f137de34d8e669a03066c6804df3857a0c640b38163195537b62a989630b6d37a6294809899bf007466f4de5800e0f0a32cc631078219646fc430d861a08f26e6c355012d30d65b789e3186a1b8e0f886e29b9708ec11e80190a6a086a6dec51322a536c600383c09b4f005c00e90f90435368e0fd81a89b2f125c1e14d858b621c946b4c5b30d7a359e32d83769a97352c74d83d7274135666ac83dc9ac70d6c6afc50508aa06226acc4a326e5355e32b8cba9aa71c8c2834015802a313a6a8d2f92565352e7aa8f5907a23a626a3cb7103e707cc4f44d3b8b2234d634a85428cbb205432e8542921726f41778b64918f231c62548c5921a2314175890a9a632a3c6294c2b884630aa353c6a700b1325e01a8d8697572eac64b8c4a9a5b07c44644d298a2a11e21c5c38b0af9347e34c854299d30dbc318912c974714e4674481990320bbc5d14d198c620efa32dc65f0cb6150a689c36f04660c2c6d981e0899b13340b284da905720ac2294d0b848214fc1504d01a5fe025409f852899fb166c1bb4cf38e5a1482674c53f0cc5337e010813e971b07842f9813f01c611e251cc97512da2e34476443b8876065c0c68a3899ab0c2c1ab4cd18d7a) (q (ReplayFast.packedGroup 6 0x3b143858edc83ab0c6c43c88650f2e0d240af81c9233614d499481a909be394461a8c31193632744a693871911032e85287250b9e06dc2ee826b06be0a8c1ad830b07fa21e43cb8d6303720b24058919b233a32ac2c080cb169607548248ed31f9a3e2c2a380c11ccd2d2e79e8f4317ee3d22526d0491da61e3c7e641d5805e163404180c103aa3a9245acf45116a3cf2414c2231cca06dc139822b063609d486f826b10521c343928a4d16960d6418282df21f62bf4009838f06e631fc3ea84df0f4e47144db933d1a0e13049788bbe96970f741a4823b047a007429c8d96949b358c1ad91bf15fa1c0c6ee8c7e90530f742f78829224914f67a59001049241b2222c46b0db10e46618853d193505a61c885051abe05a411d43919abe29ac833422b8a1e0f1413a85dd036e3994139822b072246e452690a50e4a1114224918e949b11145264b0d838e4df2526c6230a632c4c586842311f10e461ee8e65078a177429883af214a1c941c886e71032085c10a82df051a1acc1f8854294430b3c0708caa8a630f7473281b7078a17742988725072209d42ee86e710320b449478cdd05be4c6c1e192d30892157c83491a11d8246121c8c6230722463a298ce650bde14c436bc6e71032085c16f828d1bd514c60db83c50bba188c8c786d70723402c7fe422b84d609cc1ee8e650a1e0f142ee8879072208ac3798725088a465429884490f2e057c5c7444590321b9c66e82df05c6085416184448a631c94386822307ba0f142ee9195089242b429882c324c6369c2998d968a6309d40d784df18fe2bf2115c26b036e39a42f786310b9644949808019003a008403b8a4d0a620c54947822b05390e46135887907ba06dc1c883ad0b9e42943cb88650e4a07446af831509b64b4c985933a872309ac13983dd1cca0f1451088190dce4a3c66e87ff07220f0a510c26b10f209d42ee919514421c942248d5f237e2bf488187031625288613581b71cd217bc31885cb224a4c0400c80770a620c545ba8e4b146122d645a8f1c855b0ab415b8f7e9053007424b8a4c8a1f09d401a850f1bb24e541398efd1cd206dc73283dd000e28848868b4b033e23ec0eb8bc721c639e416f807108f20af441450e39bb20f740038bc71a01360e95083490a2d2d2e01a8dd921c63882510c2751b5926f65c38b7105ee26f244dc2f3144116b64f18b3d17da08945a5450f8b5a00d413983c504ea06dc73283dd012e4bfc64b80952372017c00e806d00e2451444d8a4d1d121c941e185330a76157c8a892d50236114c28782c505be2062287c2a30bba0b3c15082d10a1e11262248d82a28b4a3c40c5069a10241b4774914b1fbd143e28786032342420477491451fbd143e8348f9b1dbe3f5c1c480d30a1d46862a783950fc61f9485f88010af23b9c9238fdc8b5b09cc24b8035078a09d42ee81b707ba025c64b80952372465400e85ad149a046c3928c958892290242bc1070316001c01145ada33e46741238587192a41247698fcd0a8e159c2d688571a45467e7fd8ff5232e3efa8ced06120963f4c8cbd12d115146568208ed1206e3f2c01588a8889f113c6054cf9873633e44a54bd3a0ca3ffc8268edd17a63d228c7ced1206e410c79d8bd31fe534d669a86f9237123460f388d0918307d40f588c0a30b232c6158a028e73153c39c8398a2d345a42bc517f8c5618f42a150399fe640ec7e58069207111160e38444a2fb1b242dd5179a09641847e98d8b1db545d673583c89a27344c1ab420384061ccc1c048939cca4732186c26d22361ccc653830d047a4c044494237846e0992117c22f1381266e4cf899b1341459640085e50a45455e32d82e296d34a3c1dd8b690ada0b8a8a9d30f249209928a5c54b2289362e9818d8b0f29451e16f880f05b94516020886ea28717648a0449185be124416e5141816e099287cc23521f1277e19b831f13bd44fe2ab930ea27b0ddc3188662a277196c16f51338bea2ee2897c54b0a9e4182896c02b00623a927f6cf971eee352e1248f0c93bb405c7f682491e611d162d38a288c47352c4ee8f468c3b03841504525857a0b7a137c6230a4a1872002c7450009047613787ed001a4b3a084c11d021144a63998ca69aa3067c6a851278ace17c2892c25f2665447e40b8d4092cf13944b340e581ca0c5a88dc7330ee9444e070829e8e5f1cbc3ba5111905221e493c510b902e1042882d2ed199139ce6308c1d067229f2093cc5b024e307234ec69d07810cae1958e7298ff0e3c63f51038e060cd454850fd96ba099287dd17f120543e66c08d109713341c7284a4d913617ba518ca3116de293419c8b888d3b1a7431850f58bb24dca878d0090db531fe1bd81270faa1e9c4dbc94d169a26dc63f4a33935228ca451c443085a228a875c19b032207826fdc7011bf5425e29991a497e70a7c966856281c3038484b497b92f62fcc88150e9a17616ea864c7050dee19f2736c16109f2368a67ec5530c161adc2db43f393e60fca5c5c0e501c239b414d4a0d93e60fe24fbc7230cf927ce2cb8cfc922f245c864441b93ee27cc506841b143d29fe40b87f4922f44944a78423190124568538a7e9227245c5c58913084224520dfc1bf0af92dde17b92bc919b28c41a0833516ed110e4698443119937b63648deca1cf232c50290db885a280a86acb851222) (ReplayFast.packedGroup 6 0x392a314c80d00d918663da8cf5224e37f22e0c06d0e56170432a867d0c32085c620859304ea085c32986510c52219244dc09710d7025400e8d0090cb12b46ca80b58f2e442c05a83c090ab269456e8afe905730dc5e482eb14111ab657882eb15a103e607c8c308d571aac83286ad20b920a661489fb05d62ef240acbe318991eee3dd899e900b0cdc4c547bb95f20bac56b479ba3d2265a39cce8d04963aba381c5dd0c77410481b8ed107ae465230cc06d0c5220322e0c63b00d916b624c8d29247110be21789b913f22e1a2c6c99113460ba44c7451391b24e3446f41d58bda17ac5e68f2b08f101b60ea806c8a13020c1b8c37114a625f41778a788897284c6618cb6885f251461341498de63a22036c06d029239842064149829217ac0368275006a02547448d94829339840368149081b09d42ee851312790b662178f44829339840a442b9a72a36b45984149857200d4139826b00da09d425c928f0292025c04a801d00da12e4947827304d606dc2068c131766317c4f88c5b1c5e30740938df323fa4bc46834149897209d45678b09132e2c1c47b8ab915de0d9409181ed0a12027426287d90fba21543b887bf0386173c4358e8902920b640a98137004603b413c844a881b17748ca8b2513522fac9bd8b6c857309d464b407580ea0fe211ec1b712ae429468c41d580da09d41398c87123e14b42148bba81973984289406d819601b413986e6819701b4065823d04e607546b4881883ab032c0368557047a0af40ea8273042a09ac15c834923ca206403ec2df05ba196c0eb859300f90ae62ab82bd042a0b24409881926220ae471f859305ba32c403e43af8f2e075c16e423d83aa01b406583dd0bda17ac2ab826b04e6085420685b110320db4722928f0cb6359c1d7823d05c61a3c1f9857783ae01f2206c27303aa01b406583dd0bda09d4206881310320db4286858d08764e240098afd09be0bdc8b88a02881b09cc135806d01960f742f68275102620642ca859106da1ffc28683e50b1a10ec206853088770ec41f88caa881b2064407918505ba4b4c2d682f700250ece1a083351a610756065827503aa36b46e68497042e08549ca82c92772376423c92ff219a4bdc41541d580da032c1ee85ed0bd609d42ab826b04e649648a281d50b6218fc30c809725fe10ec2bb41d5819617ac0368273228a00d41ee8275219a025400e8e9080db032c2ab87030436005c139806d07ba17b42f583c50bba07542898805081a46541d9879b0e721eec21789410abe159c1e18eb307fa2a2a1d9c3b3091a1704552440d819617ac2f683dd0e0617741e2806d03aa2014289826b0aae086c00c925723de467c3cd800b0e721eec2178941117a09142b3840d1d6520162928dbc8e07032c2ab827300da0f741d283c504ea17740ea87030636144c4a6892f1196254471f81f106e60f943ec848d10364a444a447bb9da6010c7e647399db2010c7e845138a261ce4217479b8f361eec4028ed31f9a41340138ec2900b25043c985671d651eee76c9049117a4b623cdcf451d2a1e4c79e473981823b4c4578eb28e0717741e2806d03aa032c2ab827304d60f742f685eb04ea46542c685250b8208f430c8703075e15b457e860927123af429847039bf236fc84484868c3312f45328e5f0ada198a11ec5b10bd608f4738856d097917061d988148b1b204c97b90cd0892182c3ff8ca8885f3a5479e802b085e3c72289ced901823d12287c07503c110be2b3842e890f121c28982ce885f3d144a58f3c80db09d4139806d1dfa032c1ee85eb078a17742ab92ad006a0b242178e3f012a0f94744880f0a5110be3da827d232e37f2036c0cb07ba17b42f58275012e4bfc13592590aae4ab401a809500da143c2d891fd087615dc94b842f0a4915de36a811b0df22c8c16782e3232114964f686b70c6237e2287c275006a0254744801d07ba43346cb443b80fe068436486bb059e359c2bb442f839606aa1cac9bd072a226c4f4439585ea0bc4625430b967a08945f642b986b634e4115ce4d06bd07563da827d1bfa22bc69540cb84e608ac732830b01960f7473281b704e608ac18d850f078a09d42ee82b907fa0ec41d690a50e1a1c940ea831b1caa44bc1ca87e5100a10bc1da816f0a4a0d646628c3505f64c2c26f843b01da4ca422d81070a6e4a2414e8b890982170417181210c3110ee896919f233a161c3cd8b4a876b0d6c6f9835e857309d42988e55063609d42ee83c515fa0e3c1b987d90f76004c0db83b505721a7c392843b0bde4a5c0d187c085730f140b785251caa0c6c1ac87e704f24c2c5e9858d01da068c22d82b925122e222c6d19d0876185c3548e508a4b395415e82cb059227745e9919f233a1c2c6a543b584ea2bf41ee81b7078a17741da869f0e4a17bc21d929708d61f0221dd12d233e46742c38738876b0c6c1c783730fb2206c1d2835b06be46146f982bd25220ed46fb87031911032e73282730456032c185c6e70a4a2062065c3dd04e608ac18d8275019614c41d681d595e226645898b1711f22c3c1c7828506e5032e2ee83c50a1e0f7473281b71cd209cc115827510520ff41d783b1075a173c8528725019605bc0ea825504ba1b6c8bc88b522be167c03d900921660c1427c922905be178c605844f0876151422c8023149a00942c680c11d4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a402d833300990b661e290cd1c62255a085c04d00b6032c0fc8e1122e604bc20683c71c520c6c93584df021607546b084f704d60b6443c8a87061645c49cd440d878a1cc411e43c7809a016c065833383f245cc09780351c0e01c416cce11078a112c4ab42038a6638c48ba41d59cc2032a0b4c733194e1a72085c34f0405032e026805b021e016c085804d22e6032c86686511c6209d402d804d0fd6479c86b8d948217013402d810f0215049e01580430ad1042e02d804d03f235840858651024e09cc0f941278196194402d804d22e607e48bd81a9025e1fac608807104ea479c37a410b81961944093805b009a07e46b0810b225241e2093c65100b601340659177069e042e13a805b009a07e48bd8e110fd61f142ee91e718ae24f46308c1d18be049c4b286a92339032e026805b021e032c97b805b009a07e46b08e1122f61fac3e290cd0cc6016c70884550aae0752065c05b1cca4734395816904e6137c026805b04ea177473480cb02160c6c206892f096a36744a6410b83f238a4086818f23de4a5c2a08533094a0f7400383c3021630f20b4c27300b601340d0803522e636cc038816903f21fac6b08275078e0b6425a85c085b312bc6ca416980b601340d09173006a36cc03781a504e61c0c0db91b9089103a66c08c3c809b0134255805a809b05a419980e90d9e16cc71f805b0b62141c13982d9078a1c944ab85eb0ca6197489e86590a22145400e804d078e190494490e51b8e0d5a074c48704ea016c0b483330b6616c4283827305b21c9473080e90b97243c21485ca81d3045431f82cf08f21b540749190890f0ccc0b486bb00b616cc16c83c512ae17ac24391ef0436384400b8658890f0ccc16c85eb12ae05a435d805b0b6616c42838725093611ac708848722790cce0b482d90e4a016c24d83328ca70dac70882c906ad0b66328827305b205a402d86530b6616c428385c08ca7016c449865104e6170416c449f9d7a25fc53743a782d639f216cc3a700b6050413a85dd05b219444e242d99e8a3cf474a8f1d0a9600ac021856722d105a60b482d900b609d413984ab0aae16f42c885950ca62a0433c8429134e127a395c273095e170233cc6791ff9112e8bd87eb078e264a0b4c05b05b205a42508731066505a60b48273093d05a616c827304d60e9c02d827502d20d7c1ad863b057a45ec3f5844a8deb0f1c6ca444b84ea06dc18c8a1b10f20f1a0b4ca810892269c33c8169010639dc5374169889621e40b491bf1afa3d847ab83d71d390b6602d84ab04e60b6424fcb19146a2c4c9098af085b309cc16c83a700b609d432889c51352127a36bc50508aa01b224fc5c1093e4c148c146b1919a294233cc679189a0d0453a4679866e0cd455746538c7645ec71042d9874e016c13a85dd1cc20b6425789c485b330bc16c4651895e016a31dc2c906bd172e2e58b8716e20bb45b246298c520ad41548f808c533e9c153901e8b9b00c40158ea68a8324b42a089428b97231c17282f317c117065d98c1d05da317a283c65b239912ee13988b8877736cc8b9407380e61bd2081c10304c907ce5118b78821702c4085414d829a14a48eb418981ba158a036cdf710f2062202dc05b095201b20dfc1bf100a25f20dfc335192101b60f981bf0bd6155c02d827300da1cc42d884bb103107ce0f981bf0bd6155c139806d219a4bdc2de85930a0e02d41dd89572115141e139914500d912ee6b3865b0d764b2c171449f9e963c7c7a7914b1d2d0f9e246913c877b12ec4624333878a06dc8528e690a22255a0dfc33300b61cc42f785cb0b9a06fa199c05b04e601b439885ef1cca1b5a18ac49f07790c263d8828917f101b6730806d081a07ce253805a80db016c13a91c7012d016e2e0833300b601b439587b1196a195c09a867d26aa0c241f3850680b70ccc18d83150b8201b4395827504e609ac31485a30bd6016c74185570436006400d9257108a331433f8a6d0c2a12b425e81f3139e492c39084290fae231443382f105ca1ac44ea41f38c76194421481f28ca3246c17388c88c7723fc48640b9803e02e4070433380da0ccc32b872b0cfa0db4328806d0666195c39587b10cfa181c2ad8deb0bdd0cce03686290666144e741863321910cce2e086290aae086c00b8273265e4ab418a806d0e560ccc32a867d0ca612b471984bc866701b413a84ad08d212f40d78a810a2610a4199462980da170418a82730e5617bc8528e690afa156c10d80171ab208f425ecb5f138e27841738ba0862b1704036872b062a1ec465a8657026a19f49aa83e7097a0c24283cf2d0a0d12f632b87b10e5619f465a813526aa12f40e381cf070212b42348471035617747308a330c7512f640684bc862b1704036872b062a18a42f5805b0aae3a0c10d826b04e60d7c1ac80190036057c92b8845111616f2314c3150b8201b4395826b04e618a4036872b1eaa0d643958679104e0f9c00c801b047e42dc0db87e68ca31cac33c8f2a8c5320342f746198d7219ea18ac06d0cca186432885dd0c7609cc135806d0cca18642e0872b04ea0c542f58557255a4cbc730821b01960b6400c801b0a26495c422919f181a091452043158bba18ec139826b0b8201b4518844902be18a437d85cb0afa46e418a823f004242da30cc61904f920362e585cd07151946741863314da) (ReplayFast.packedGroup 6 0x49224cfcd9b0af5063e6ff818e8487074412193089267466449985aa878318c41e048b980863b420f9c41900f301e40f98c20897712ec5bc46738ae619ca0ccc199262515962a385e50aca3392450cbfb1fbd151685c90908a6740fc80d8fdb20fe03d483d44d3a3d6371440b44b1a04642548488fe501ea412a190ceb51dd63b4407a8ec68403155c2dc41f389a60fe2098caf3146e0c84572407780ee03841878d0a8227267c089808f021e02345fe41159c5e2c02089c11506da08040989189022637a44cf41778c0605dc849854d212105de2a38549212904560bb8115133e4c643f584ab095e126c1008275182201c44f64177896212bc0bb88a1028202ec299846b08e24cbc8f786d90a8a09c445c81f31ce640dc5348ed09173398454086b1117114ce25584af133e080413a8035043614cc7088bfd00e2433c134935113c927b6402891482ef09c40bb49e985ca0bcc5f24015a2e200520bbc99f018a05dc08a835706d63a2a4f0c9e11d960f4c76449e187b20f5481048b7916e2d9a0bbc27102ee267c100918922f612ac09780351c0e01bc03889e113cb12bc3f582750f2e24524f0c6fb026638820bbc35f06ae1a444cf803504362ff429b817693bb42441ec8ef281bf037c3f149ab93560b3a4ebcff9049241724e8c2b5256d273e132914326cd1d062a88740939709a443c49c780a2395a4cfc4af0956267a4e2c6f90dde33f24dcc10f1372119c59049bda0b63e540bd8f44914326f42ae88a0937b080459489b988de054234bca3f066e0cd455a4241a512457c120869709a926a620e8bca933f08044cbc275226a24524c9c5bb258e0f424c8c17b09dd05de0378176931f206c94592908c170e3c3054965871e25940f6893491a3075c07584f68f73079446843738f720dca495c325067a24aa44ad335222222524bfc56d078525961c7860b13d1248e539935e833b025c0ce88fa91c716cc2d88efb11c519469638d6b2492198c66845cb8ca2394c21685ca8c1707d4696418d8046248c04841698c1605a208fc18d023d056e0ad84788d07020c55a432b8d060caa1f3c59107ce182a4aec5152279052e32f814a91b3005c00f88d8910322044be494b939627924a2d2411945250e2738952928334fc4a64845908a2e1a479c26511e61d92320d0e50c81248e70a80ea91c70db4491488f91c6223a371c2f50dc5141e28c8506889f13e422745f98e2a17e211bc0af046d16661a3895c84c7166413149318636303a0ffc1f903fd24b60fd8e9a92471c94722491983f63432487cb03170124360388e2c8f1b0abc3c648ff87aa2bb2149d10b08260a4c27b48f787c60ece1d98370851b0a3432d82e316ba3472471c2f7174923661d88730881b1304951423da17a08f4216840c91ab23040bf817d1e19103685e840d04790ae614882b8919b3d2482282451ffd199e68e82e288a7006433341078232041c01140e5853a039414d415b8356056c0b08452918f2e5c48c842d172923067c4903f02f63cea198c8c106760cc457c48c194760cbc53a429981ba0a621e3c1cf16190a666db83c70531127e24f8a3c917b274483548b58b2a45bc8f248afa5fe025c8fe82a0912743c48a1488ba58e16ec2ab8dbf11161c9c9c5488b8aae16e42c985bb2492222c2ab930f2492245c8a08276911745b40e4870290cb10b447041f183e22302131c2632331143e101850f0c8116fe33585be90af04e46a748479a760c5a314c62926c5211652582f712f10c06180892312560c84477480da0e241dc80180691fb520163cb84130baa0f02049cac301251f9e48b87cd89ee205c3cb47c59c5606a20bac647024a05d4242473189ee105a328c651126d0c36003830c8ca7194c1e983d51e091cae0ca88568ca3194449a4713882e1d3454447038f2e245a002c00500b11bd651c88d48377300c0dd8c9c8d77225423c469d9a423a1a32cceeb21061e4c83746539dea0f648494651884210b4498460f98f231d42108c688b97109461c44438886282c2128a1e8b1b349449745698b86211a2a0c42d0b11144620583dc8a0f332c389871d199d13de0588e2689db13b41e1444b93ae112a275c41701621902260c6f3197112ee60e833114f9121e3788c8c889742a462e440d8842238a0ccd0e12649063e0cc818f03c10f466df86d4878f183c8dc433382f23d82186c4b306290c2e97a929085b3058426b42b9851e1f3211ed0bd11d2109454e42038b2613aa0eacb8b053905a63188542825b1a64843410d8b364472085c9e3098245c2065c58d05ce0bd456d405b9c76426c84683d12125013602684b100b50136026805b021e032c026805b03f245ec777827500b601348b9812d1c2207e48bd87eb0f8a0434065803522a236cc29b80712346114c15c804d0196042c02d410d80b6013408680cb06aa042e28191768197016c026810f0196016c02681f904ea45ec3f58e1122e635843e281d502160b641018169035208f41ac8035192e45449ca8db30a6e01c40bb8e7d0dde1bec704423d80b601340659173078a384416c812f0e6608f20b4c05b009a07e46b081d5021612ec0658e1122f61fac3e29173025e09d420684f9040606942e583c5061a05a463e420380b601340fc8d6109760f148b982751c52325c10191508217016c02681f9019645cc8bd82d90216)) (q (ReplayFast.packedGroup 6 0x40f2052c3a9013609c406c88ad094e12b4243811301760f1429982df014a11d42378b1088eb14cc23a858520823b4427587928b0b14b41b884e309e913ae45c8fca82db498c99d409b892e03641348b29224612b436386bd075209d42ab932b02da0fa42c983dd08f2455c318809b12b905b69958557235e05b416e865082db0af499a93ad08f1036695680d909d60d5435e83a917e2129c089898504ea35ac2aa8433063601fc2d184ad26ae05b438d8d0889d7036413a92c71ad6125c1ee8557255a10cc1aa931907850afe6fe87b319e903661d484c1018a031c37f80d90daa1a3c15f4475917a40da06cc6ef04d2496438680c722da0ea437f84a7018a121c956821501b20b3c95682150aae01fc2d1811304ea35ac2198d790c3a33744968985093e05b693691bb26ad0366956855707521bfc243926302360b7c8c391b1092e031406380d9149a044c50988f50a5205b422d9312857f28bc6a08275258e264c2aa83dd092e0f0c16b8017003a4c64395847882570afc095443d822609d4403935705ee3422219c27514950ea651b846b0d3e13f428186cf0d8a1034089827501760f141ed8497095a11542ab92c7261e16e492485931a820f0c00b803d2632086c8e182a3170210cc24f83a9117a34221d4c6590aa24b6477183a91d2d10ce9368807093e23345718ec0881b081c1c043e98b2638da196c1ef1a9908ce49193468383170c2d381c084631b344fb421f8aa6053433d41db89d64c920a6c5910d1504ae06e81131022065c297411d804200641198764820305e451a408b856a04aa042d3b5086500160a7800480b3195c4fb40558226040416d400582260532000d0332032000476793ad204a2fec7e44001810a3ce40009035000a407c12582cf00aa013423a902f0db21abc58c4055800240d48198ecf1f92159c02a825500b1015602a903320323b3c0009035010a3ce47e48bfb204a009c2a38277000a0b3c23a808a819b0304505408b9e72407c1258de1205e1abc0bf885b146a3fc40fe8a6280ab40cc80c8ecf000240d40428f391f922fec8128027054602ec134808b203e20c40a380550ea21d3c3b3875901f60044069902f08ba40aa045c567004e151c12580cd0116348a066c567041e010c01385471fe221e481383870b0a018c98390ef0eae42fc868883f0e6e4c0c74383e9087a1a1432585ff0f564cf2042c085000b001441840859f92033400082cf203e09d405d9035203209c48198ecf0a8e159c04285e507b2348c8128d89109211d485f902f0db23a1c35782eb18a1033616680051f0d016698190bf1092348a002c001206a40647678029028e40cc7e483d90ace010c02c91671a45000600282cf00023ce41668005059e3f247679033010a11bc8124085808602ec3c940059d9e20c40008f390aae40640a38085204a117c71284af000a16ec6b58355012e447c2538806800b000479c8085204a117c1e288312032051c01482a304ea025c0b7800500863f22042c8312032051c151808507ae40ca042c029023a1f82000d019043e3fc40428245203e20c47678147018240cc1ec80010e9e1d543ac87ed03b640bc23383e12049021680c8231010a3b3c8198fc9019a20c4196827704aa4c0c3ca875301820152196c3510b75033680c855704623b3c8198fc917f640940428215043e407c1678475205e10340bf8a35020a1d9413b8b39046216ea042c231043e3fc480c8de31bbe09c41348ecf1f92021416780cd023628d2066d01f02fe11ac81740858086009c08980bb00c2084418d8831028e015444f89a1132a26343a5874f04ae1cdc3ac80cd019e02140f48df5237908c613a8ecf018223e210fc5950aae087c13585b8843f087c80f85951b86479493b8812843f165418d821f116a204a10fc26b2739022e030884910a22134862875d10b208c4045832d043d142e13a850a84ff010c169827e855b17d42fb902885570ab41558f988bdf1c942f74ae5871e0dea389c71322392b763788b9e95b71a4485847c58f8a06ba56cc92f085630ca56bc48d1b612b4687e8276959f06b40ae8106957329b43684ab58e021c2426090bb1511216e954885b043d1bfe37b86ff0da92a860d89289247d0a1614284c49353164c550488585be181c2a141f783ee30c40f78a0283ef07dc839464d822609d4326450b95f6044c13a850b15b1106e08982750836307c17589a9110a2ed24d4c11304ea106c1758bdf13522eda552c63f1b3d2a7617582f116c12a2e38a86b495131bcc8024a85855e3552247c48f142529ce62e893d084a31523b9cd050ee64402538c0290009299e7ef8d8b20d92996579842115f50c7e4bd831f148516762ce823e94c742d48b085aa94a307ec0d68105022e063a50dca1b1601293623783dc949716e42c9911e94832a4c2138a90947f2e0c2138b84912b225423c45af8b5e0e8a51ec06f242d28ee2538b788b6b0cd49ab44618b6a11844234a39884e25ea519c1fb14651a5e34b8c53068229e251bc46707b928ce8e181a6944730945428c710ff631e250dcb13084e2c52509c04f027d282e2f2891c93f7299c96c41cd839a37da4fccca30b4e327a4dac6a917350c7e2108131826226d4531831f14e126d6194833517dd266e089827513351cee4da8afe870b0e14022873a93db35bc74349e58aae) (ReplayFast.packedGroup 6 0xccc0be817b1e9d0cce199907a8bff00b401480311d3117d63c3887d21b917ce3a08c6a8bc7152c46745db87b207ca0cec6dd11ea067213fcae107b209fa2d9c3d510dd16c6021875a8b5b3abc7668f070e163bca2cec03501311656046818b1b6a23d22c8c275075216ea07ec04501f914ee93682750a610e261609354833f0e240cf43a98d920ea2226c53b0899100615f84008b1f16748ea4589868e1eda0b1c16320e916164b285190c1515e60f587b88a6b14cc6c342378ba608da299c275227d14962a38cf8816b205c05a44ed9cb624c2275c1fb1c05113629b844c837f06fc4bb44e1841213c4679423f8cae382a039c073047d136e0f281e703d22322267c8d511823d0c0bc8f928987026c25c4453a29e452220cc45304e209cc20c447d98c2138462c445384e24824580893d06360d1c5fc826704e62d0462e842d1a8a316c9408c588833452422543f19012109c29641c18e2207021e5c58f0bb50e3e307883b1966109c657427f9d5a0f4c754426f83f226e2110c3cb04de42ba025c04b1f5a3ac47dd8f7317f63e620adc0d90b75035e88c85e280973ac47dd804b1e36056c7de855501ae00ec1f4821b1f623dcc021822081fb018c01380c101fa3862110c4671f6e018c01384571f660f64060847d00ae20c43a78fa70eb205fc043415b9f76151c0258f1b004e0f6406085e5123a3dca025cfbb0096056c2f285551f79056e01b80d70bca10647de404b806e3eec06b8f990aba086c1518f7300860f64141845707b612b42578fb31f5e012c418815b0fee1fbc3a488491d0e33941688fbd101209c4445415b8986212c7d883fd08c5035e0268eb1071e3c6c01382211efa056c7de826b10f23ec41c38063275a3eec7b98f99041e114c1258fa7106209fc06b84571f650e3e1108f7d04ea00dc6c342219ee63ac4139815b1f7a17749d68fbb1cca3e642a383d908f632fc42490bf1d0e0b4416988311f4e091c6b884af07c5056e1108f1b0b4609d47dd8273255a155c7cc804d08be025c4e9815b095e129c25685bd07e2004c40c853115fa19b440582f7071e277c8dd42218aae3eec758802700fe09d42ee85eb0bda0f640608f730086159c02b8e470e961d547d690bf10a64eb4110852304e60b443328f9911ce247c43482d322f620c423383db1f4e32145e789a688a7018c229875f2211114e7b9856710a6348a20cc45f1c4a16ec6b580d9094e0b3697f87e684df4abc3ca421182b60a0c02641ab96f20bc44f8415b809a11bc0d5863f095e0f140ad84ad07b6115c23382a30b661c9434f82750bba09ac2f5827311c62f3c1aa834b23ca0af4166826f042220641d5cf95005a3d12137c54903fe213c42f862104de2e6c2fb866b20250b3640c905f1e923b747cc80c102f62382108c8191ff63e548288ed920b23d14108806101a603041c241ff8a92148c2bc92e10cd6293a0f9c0c11d8506ae1d085b30435056e13a80970a06056c0e981cb059a39040d5415b8bd609d404b85030b661c940ad84af092e01341ed846d006e2f3c13a80971b0a21aa0adc275012e39040ff82750e4a025c28183ab08be001428085b103562b0c859815b0a4a10620adc50303562b0c2808c67090e056c24481f31b2907fe22f8275000a025c28192ff0e4a066c0ff8633231616b20ffc275012e07e40e485b10b661c9422f80050a0212e432e86b7099e07fc20cc4191b290eae22f80051a5103f686887ef008a0ffc07e83aa87f7450c9b089ce864b290c51c8a588603162499b41a189ce259a002c005012d067e10992c082db3f645fd903c81bf19e418084230261001608d80048197114c50e405582720b72002cc97000a043c22d8005033e01541399297255a068436c91ef0a6e4eb48a4872f0eea1bc437791b9154e0b7c06580e9207a4114820903720863fcc7688fcb071217d41f0856701bd03a67768e8502da10b44ed8e171c39032e36c80e908ea3bb474280cb02db2e1c216890a81970cf406540e9918e03a4495890081d303a4595842d164d03a61928c17085a306202ac00503164eb415f8033009a09dc0b6805501d105b694b93ad255a47bc29b8005009a09dc26d91430342067c36c8195031605bc29a82bf0066116c276801f000e02cc3b28e0d0df615f46db816d181626cc64a83fb08ea13aa276d3ad23de14dc002804d04ee136c08344eba07e40f4808886d2075136e026819f032a062c15f8033003a00840358765187a1c0437d91b9154e0b7c2f98497092a112a002c2bf05b600148ad44c188d6148215fc07f08de087413e82cd08e24bbc05d87b5057e130468d8bfb1d0113063da8551098233c468783d301e913063cc87b4857f0afc3da42cd9cd209d4166932e88eb1aac822903f0d52410a229ccc705de2f7214cce6925dd098e8638e8682db057c14c8310823f1044131841281b7036c08f40a584ea0ea406c92c7098202940b68c1b2386350424b91af266a4eb4089847909da0f72206c7290819029682383a901b24e2413a92c7094e470c2298557227e387c6df884709b60c7c052445384ea35ac2ab843282db125c13a83e9075203640898c1b238605b422d84530c8105b61348894814b036404d88ad094e044c1388497075212b413a8557014a4cd4931816d07420fa41ed93ad05264d5c4038d0905ee230481f903b1b1a))) (q (q (ReplayFast.packedGroup 6 0x175c132461d8cce09da2c1c33b01e6015a007c00f0b05165600785948c33003c88b460f801e2b5a186c00f0619087e007821e8c13003c52843c1801e0f022fdc00f1265063e007818e80ef003c03b43e7801e0f9a2fac00f1135143e007850e8313003c0c445ed801e18622f5c00f157d177e00788fa8b57003c5104591801e444a2bdc00f1419038600780e089d7003c2754569801e27122b1c00f21d5155600789f287e7003c1f94529801e43a2293c00f19a11456007865c89b7003c6d844cd801e3b82264c00f1719131e0078dbc8907003c6f44463801e3462207c00f11e90b5e00782d6800f003c00343e5801e18c21c6c00f07c90e0e007867a86ef003c317436f801e18221b6c00f0b550dae007856286d3003c2944359801e145217ec00f11750b96007848281c7003c07142cd801e373a15fc00f06ed078600781e0832b055c3fc418b801e062c7ac8195000d0a96164838080030a9c00040b9801e2fcc01080b8808f2974023429983de218a023ca35008e1cea140c7d1122909f64658a05071a436a0ddcc9b178606ec5c1426383ce07a44f18113125d095e4dd82e51391091654e8636846310ac20e8946844f049439085fa833b0f14719411fa4ca21e408f4169806e4ee202bcfa300ae3e6c14181691f4a3e2423684ad08ce012c36c8fa10cd61aa4651405784623a9a004c19d00123e6c2e681691f4a153c75383c501763e8c2f2891d1ed900260ce8ea7017605a47d293ad078a3e8c7b685470bca247423d805710923c3c1ed87ef1f3a002491d83fd08c63e7a0cecea704ea05a47d28fa307b2179462e41699d4e089c78782450aaa389401b845f0a6a3de40b48fa11f12067413a85ed0bd6025c2208095094e3a2429d821104d6433487d8d35099a08946398940833b117c01b8e250aaa35ac73185bb094e12b4166845f094e38946a0840d087905a60078a37033a164404b92ff0a064bdc2dd90cd0f9a17b40a6880f02d109167cd823184623e8a113cfa3044e3e6c118cf8917f63db2113cfa3275a3db402bc0431f12009c1ec80c100ae1d2c3aa90bf10a63a1c2df82d300960b147c04185884a3682051c0a3201e09147b44073801e01ca069c4e50d02055c0f487dd0fae1dfc3e98867030a061c26484c71516457406985a7081d07761b38568814319ac025400f801e0a0c05041d98dc222420e5c5e508f501a601385e50bb5003e0ec81cb001e0afc0a884ad03ba01a20f9c88f1296283a0eec36d06d22062034c0a107b6003c3da80a119ea07747128df1145a36bc1e280691bdd077600782bf1aba00a46fe83c50f6a0a6470080bb0a8e282a080c63f16f9003e007836d06d234ac030c4ad095e2062007d12325de003c01391230f6a010c0808003078a083c1b683690bba030402b82990e961d545b590bf10a612b42578585123e37f46d781f3123a3a1c981852300c2095c70285270e6e4a5c3c18d5c801f02841ed8ce3078a0dac1b781dd1b522dac3da8cff1a06003c68a41dd99fe33bc0ee8709082e0f143da80691a06343c1138d1504924b7a113c0a117ea4c9210ec4db249a2202080c0a10dee072c67540a18142040468741d38a96488a0d3c42709790406050810106da0da40268cf525de044c0d38ce7043a26cc0e99395219108763da82cb057a346c2b88cf083a70dac1b6870506d20d5c4d98359046222c2050c04d01424bbc03f9122834f0db41b482c9252e43244d940a182020134977827d043a069c6a18dd71bfa0afc9ca8d751d02051c05041a78176074a080c10104fa1ed41b5836d06d22dac02692ef0176044c0d382271a1e33dc67a8cef0a96159c122821d19c633c415f82a505a60bf46738b99138603441e982f7050219c42bd422784fa040402692ef0176044c0d38b6b07061ed4107802b0086098c6fe8daf1bce0f5c6b98245044e015c10e8d2b0e96372415f92d70e6d098e13e810116d6013497780bb02261ed402181a70f26386c6e08245043a350c15f82628b93010c015854b0ace0f5c4cf42638f6a0dac1b68e1b04c637020d3cb6b0f6a0dac1b68369034e074c70d8dc11bfa0f8c86492971492098e6ba8dd7028e0b4c17e89c283a71ecc3da41a78f6a0dac1b6836919ee33d467783e32192292467882d305fa2b2a080c1cb03a60db41b485f5009a4bbc05d81130bbe172467b8cf507c6098c864807f252e069c0808ce684c70da41b685c919ea142c089827d043a179413145c981761ed43d9827c84c71ed42b3854b06da0da468a8e010b920f5c1f1866504c5177e13e87b50bbe08743078d150b9200ac02183d713d9183e2a587b506d60dbc2d88ce319ee4a841238cee8bbf152c3da85df049616c467b45f59cf609f43da804d1a1e4bbc2f9c043017623fa2efc7b51a2a2fec70045c98f6a35fc6ed458383a2058416b45618e3e401a12cc4f7082505f60be8fa51e3205fc7da421388d21622051c24704963cba050c3d5014500fe2a685f7005217cc3c58a5f0d4a1a843f1803f0fc9019601a873e807f1c2c05181e50f5e2a140aa876f0bee03441098031070602841818587107e00fc2fa85611aed00fe01f80650e6d0286324836502460344109803107061f2c3e787c90f7e21d40e1885d0ed2437405085610bbe160c12c85c88c170f5c454417d8c1605f40bc8f628c173d440bd907c8667) (ReplayFast.packedGroup 6 0x3e542a581851e1a03041fa41859f2a152c1e38f971d4a0f5443787e321a242fc2ab83cb006a0f9433d83f51eee06147c743f593623daa1f2cea524b209549818f6a878f0e4c2d183c71f290f2e7528f950056182c7b543c79f2e3e2c2f28f6b1d4a44b430543739f2e0f6c1e28f950bca151c7b5847b109e217c9d682a3146e396422b8f93009626d47c840678596019a1b5d23b07fe1ff43f942a187b211da11cc4cf02e5059e0238a3102ce1ef42a1823923d9068640c903e8233046402682a10586446c13a855d251e471c2338b23158632d40d083db21ae1a92150c2750542001402693ad08da0b3a150c3c705b90406080863306d6144c150436b820212b408dc11b001f0dac1aa81fb020218cc391865514da15f428185c7275a4cac9568c67001e368a1b5c36b0201069e6a381a7127d0dae31989f70a06121a150c5030d79046e280844a82334eb40264101967204041aa86e68203046408d8b390a060a8413b8ab506d647e4080848686d733741b542a1842206f48fc82a105bd0dae1718667038e075c85a84011645046628181191a662ce437341198a060dac0478119238604ea1b5c11b07d60dcc1aa86c70a6647f413a8d6b258e0f2c38083e5003e04e41b582dc87cb046c13a92c71ad60fac1b983cb0cc2140470a84c2879709a41f5837306aa14cc8fe81fb04ea149c1e580ad0b220b7a1b9c503090e3374136c1fb23f640b456781ae82372ce44d9835504da140c07f863f2712046c16782150a6a1abc8fe8659135509b659c89b306aa140c10880fe84c705541128e3483db05cc4cc89e30e2a098c2d383412376020c465899902e6278c0f68cd70fba20e4136918d140509b64cc85a702e6098c4f1834103da478c8f08a010e2a335c3eb8867252a276433f869f0bba16ec278820920fa46fc290826910f21cb46c8881920b907b62d38cd70fb6218427384e5140628042708a07094e27c42b985e90b8609a44d641df84223bdc10885ee82e7077c546837303da29bc1368a9102e62a4c21680f707ea23820b9c1ed14de0dcc0ef8a8d04da2a4413a88e1050a05cc4c042c78422192a136c1ed14de09b4255898084db0dcc0ef8a8d226e09b20f6c27111c207b41398a93085609b62538a7c83db2a441f281ec82e7044c470842902e5077e0ef928f14a907b61398a9283bf125c0ef898102260b1c47041df94fa0dcc17781df152619242b9867510fa1f7c6378a6f09d209c447041df86e6048c1b2827511c234140f687730eda09e43d381df0dbe1c6c3878a6f152e09b45228a35013a096c3768223044a054c4938a6083bf09d447093a903bd0fd6089898087cb09c44324373952a0f941b98519148212b453e43e586e609d447083e5085229f21f2c4ad15290dce54a84a915210b1e53e84a108522a42137c11304ea295c4c382eb14ed06868e384b921da09ba0b8c171034225a4271896e858310a423e42bb91c2250c4a6429da28a12e2130c69101ab470c18b40898c0e1b3436186cb0d720a7406a8113235a022431e814b0cc21b1440b82808297171c25c4089a72a035436186cd0c0e0b0471586b901120b1c6d18e5907ca125c2b68de481131b3436586b90b8e0b0436680d502261b0c8d6834d068e26142388305078a02ec365831b04f2185434f8e5907b61b9c15d814b0bfe39548978089136246aa044ce951db6022475d414b8dce3fb206ac6cb08da0a7416086cd0d861ae4303855b0436006c89882c10ab6086c00d80d50032181c715804d251e09dc568845919d2052c932826107ea384a15dca3513322b1c57880f306e60aea14ec60705820a7400d88268adb0df41ab4465931225f41798978865b244c65682f30b950a6e30382a106aa0d3414f92ff05420d3414d915f0c0e0d5414f8021058e1b3455b83530f8a07246978265065a09da14dc60705420d541a6829b053e04d417182a1069a181c1aa829f00420a6c09a84650ac615b431e8dfa8adb097411d446585420d34163860706aa1b343e281c9053e0a6c09a80210a0218f417187011bf608ec1358702865b11b402642a185421c942818adb065a03fc953432d8a060a843928adb058e2c8c8fc82e28543140c19691f90c0e0a848fe8d87003600cc59180ff05c60a72150d1f90c0e0b1c59184651b0e006c17182a088cb2a248fc86071672187445743eb8d6e1b0408082bf071a154c924410182021b2c364832d88e206ba080c47108ca09c423283eb145e1c046a081130422191431986150a0204045a8880726ae0bcc1964101945e350408044658422154c36586c915861b043ba915304ed0fae30087010d961b248d18ccd07d6164c2b684650e2606ba28ac7f50c8107762d085148007000c0ee403f800600fa382c00325311bfe00187848def000c3c441c38006070a376c0030e8d1b8600186ec8dbb000c42146c58d861ae415f41f983f245ec0d446bd8e462ae2357c5351ad622ba355d05d0bca416a352c39115fa004c17b8c2b11951a2e124901c8d0b158c1ad467b8b26345c9dc4671902e1cc2336c2cb275919762a88c6b0e7a430232cc0d908bd0e6601783988ca312b4141464b836e4432320d26504ed11de1ff847686230c4464a463189be21fa228c02308a222ca317c5e50a4903860fd8f59185a0b3c070802288ef4ac402284768a130f8c284891e8c43)) (q (ReplayFast.packedGroup 6 0x9f2070c2b101c21a441a691b90a6606f2158c2b10c7e26ec30a8501140601342568a071a9227fc315863d100e0eb453f40e181c20ac613889e281c31404158835502660b1c0fd80ad226a2364047808d1c2a0382163c04d100d0ac60808501140644543eb879f13b201344dd831d100e07ec4ec913500fe266413489ad044a0932150c00500ad0a2e19b8998809b01a40264273894e27c2135c5a713310086010806f0ec9098e05a8c6484af39fc5bb89bf05e62892122c245175a2dcc1748c4e848b27a445b4243975e45340494241975e453488242318c6e091412b422993120bc453c42118e6a082c26041db8f4e1f1c13141d78b260dac2de40d78aae035a0e1c3bf09460f0a0dbca730462320420f894e835f14b40f984211011019e2ab856900ce1b2c951838283530f5c015854f25561e5201fc2af007d0686335865c83331a741f041858dee1eb412d416785ee2a3a0b1c017003e4c64408414d835e3aac0b940b58752155c27e82750169050e25e84271a8d04b66a082808233046410884fd0aae02d605a828082331b3c36482110752222a05acd6b258e49242dc836f0b26388c05a410b822627c207ec09919be120a078c5bb0cae14a402c40df85660ac402540d7806a19ea066c0270a8e0f6406640b19146110a049c71b0e2a333a03ecad9183901d61fc887b09a20904446406985060146034846708de115c236803706e6129c1d08497073e12b4257809300a2435c58f85cf241607440e480b109ee23440d4807d00ea076c554859b0c961ccc72493ad076a058c1458047034101f690588b321ca035c86681b680a30dcc22b846700d20e7c1d0807d00a210c40cc85bc80a306dc26c88b3039e0744028407d895a01a413a84a706e600dc236845708de119c24b84af012601f473281b70a6212b413a84a7095e0e7c2ee846708de115c236803706e609ac13993ad21f603c4352874300be46ac311802d057a2e44309856f0a86160407e82491ff23fdc06f8ffa81fb41842ed8eda81e303c43528f4481e31a947a18f291e923d1c79f822901bf1aa42b2407d86e600dc236845708de119c03484a7092e12b42578093073e0e841e282c70b7a09d4866814d25ee4c94139838d0cc603c49d6807d025a06bc06f880c81e339240d7807da75a0af403e4093873e024c86f80f101fa0b1c98840fd84d6192c111827501fa09cc0098afd263e1a9463f40fd84ea004c1118e49128243ec0d7831b04e62bf498f86a515ca1f543d389b7267a042c1428c7a81e34c4c26a9311036d024e58f86fd048501a61b980f10232112c48b80fd006e11b422b846f08ce0e841cf84ad249e499484c811f275a050c46c841703a2072446881a9057a024c311827707021bbc45980688287426448b86f30df62a0c3e082bd035e188c13b8381038a1364034ce4900d2028c3358e4f213d01a647e81431fb63b9483d806920fd03f61f48e63082103c608c846708de11b401b8373050612b40b387f5078a09c42ba8e390226201c9ab80f10a760fa48658335087a017c4de8743060605ec7a38f3f1e521aa42c3856481e302ec21e805f137a03c40c2817b20a6413c07e8ed6830b3d0479f82a11d29059e01b846708de0a0c2ba91c3095a044c08c845708da0dcc37986fb09b2059c9b78e3904e24d5c13491d10a761b4472483350605059e2338457006e0a0c8e186fb09b21bcc380846f0aea2ca4256839f023211b41f9857b201244d42ea820707d21bec37981130da2392437d870105c6388440c8167207d05a68e184d882b702346da85628233129c141410d97820762049c6d9058e222a01bc15b006e01fc1b982830aba4eb422b810d095a12bc23684a7092e024c18d83c7069e0d5415e81d7174644ac29d811904ea361c2fa858500262bf40cf931f0b4646ea08cc53b26ae201c0f78d09199646ec89c81c322e1024e141815b08da12bc9d684ad08ce1574237803706e6024c5918051123238546c38169030a2a8c16c82c707ca0f2c08c881887970f141e543e5a37247b440981b68797112481c42d988ce11bc1b98b2300a2246414184a7122d056e01b83730e7e0a0c2ae8467275a043404b809918c60f14257846d094e125c1388275018e056c1b48cdf033e0af414480ff1c92011c4064093818a01ac049410d88ce04320b2cca1085a3272086c37302ca115c60582d90df60f2c0864165806e4c64631845702c90f2e3fa8168878f13340cd85de86e70f6c141436b842216e219fc17902e5090e1219008860745c464c83910d55090e9448da90486135a16dc697067d0a4e01680291d2d09662dd917d0d9e222a0e1ce4322b1067e6fd82de830b00dc0b4829304b20b3c08282da82c7058c72f867081f700a4169814701a203ec3b18087a17e1ebc59b924680c705540e187cf0605017e02f8f0d030a3e2c0318e251f1e00dc29a8f771d4a117c7ca836b07b63e32031c05f1e1a06147c5855d06e643b202fcea51f2a0f1c7cb81851f160f64060802700fe00ec9068f6b00864ebc3a5874f0eb2017c2ed85dd07d2119c7c78063010e115c2678f91057a067c7bf405f830a3e2c7b580c107b2010c9d7874b217e4c0c12a874f0eb20f1c7cb803b241a009c03f804b21b211cc3368f93099e162c0438f7700be495a1e3c3d90182009c2f28547123a3daa0c2cea507aa) (q (ReplayFast.packedGroup 6 0x5ec08642c1a55a15d215fc53b0b6a38e204dc0d92386026a158c487016a2b72155c275022610bc12b842707290a6e089827113650a6608988188517157401d821b051611bc78b428b9d3e0a2c79a8f450546051c14183c507b60a640228f5e853300a4068849c8517119c2ae82bd1d3e3c8c0218f45028e0a8c01d833314e20f141d14139827218a213eca250e8a268a139c26d0cd63c0c0a38fb884db012c0a38f0684d73d747518f671e923c9c02085b2845f139c117808310e5090e18c8a2b1a4d089e01b83dc8407101438241f9821e07e20f6cad323024a0a0efc2b305523fbc3458f3283b303d476641b5942e0bac5eb416997ba0bac50e416187a622a20acc0f51d25052e7ea814b1db905467e590411da20334821414ba0ca0334831413d962a23e42158b00825f04bc0a8413b8056182a04fc6f9013d04e606f82aa80f3155403c402180320082049c71f012504d6044840682370fac14d407583a201d208ac2c90596012a04dc6cb0135042e2fd81e0820f14fc1f3409f8de2183a03bc6091ab501d60e2807680bb0a2416e40038a32017408a8275022601d4347811b021609c4573800305e20bac8458b79020e2eca001c11504ea146426f805d00ea046c0018a7d04e22b9c62e810b0d1e0a0428d85610fb2206c04f81330c7e1fd41d2813501da04e421c84470902315a09cc06908f104d602e85190502045403a84df0a36000c347811b021609d453e827115ce027c0998d4107de1fd431f8c5d0ac21f643b88c4318ae111c1dc8069021211e204fc27518ba15843ee877f0fb21dc45bc84bb01e6027c6dc8c5700fe111c0b4411b8a32045413a81d9000605cc08a811304ea109c502807500ba137c08d8bc505d64e9408a8275084e137c02e8075000605cc08d8bc50226281428d8771103621d414c811304ea28141ec83cf21ba171464f84991915046e213868f04ea146414080ad0236322c223866109ba04f426c93130926464c03481c507da0ee4228917f08f200cc4cb411b822609d42138a050a32089c89b8a3f193e041e0998d5280eb000c08a827500ea109c9b540758006421453e4003822a09d428c82810226017426f81610c32000c3fa86fb1816304c227843902b204e450d811b084e322c5e28b7b103e1f7c03a81071941046e28c8281022a000c3fa84df00ba058437d844f04ea286c30c81590272302c21c8c1302262ecc62b8b7b103e1f7c03a8c61020f0de40ec40758a3213ec08d911515cd000e28c828109be017408a80ad026a102c0fd8161000e09b41f683ef04ea000c213810702960564736813b0b5e113c306869b143601d46028b4f044a2a1a001c4df0a320a0402e8115015a04d428d8002826b1e5c37d91c4800709d462e81fb02c2001c1d282810c320fbc1f6840b0296056462b844f026a19fc5d980750b8a193c5a0881d00050566816925a829702b4275925a822b1464026844a80bb146402e81b5058209d44a0405d822a09c408a827500ba109c64984e302e607ec28c8281015a137c573826914362d3c92f8c0523fa0d3451e9160822b146426f811480bb146428d851d09be3164271817300ba04560ef844a80bb31641408275015a042c0fd8069022a40248fe8bf90d12056402e814b03b309c4573414b87be044c13a811b03f60dec3ee87d3099610e40ec82fd02ba42cc3a6868d0b2e052c24683b9057e09b408386c318cd07660898275023607ec09081cf03b203b46d1813b18ce2c8c308808d026e1b0c35c84da80bb044c13a811b03f6042c517820300ba143c20c80ed0242076457341158f2e1b6c20986f30df615ac2e88e3122fe102436a8353022906d628c847d084e4562070c083129e169c4a940d386864522028c04d140a014450481b503da034c501804d140a10840288a09009a281413580d3009a27f487380d31406090c11181b513c607ec07080ad24961f5c3cf80c900fe09444cc4243848607ec13980d3140601345028421226a27f2139c04d140a0144504826b01a60134403807f01a606d40fb89e314060144504804d140a09cc4d6842d119607ec047808d015a266419b92550bf227643eb840910ce36d46038a0124f237dc1a481a5154109ce1348243809a034c87341b581a6013413890e681a7034c13940e180a20a2c50440d380a228240268a050856107446589fd041202b4254827113c6034c0b984ff092a46b44ff86ef0de6350420b83a5036a4024070831b064646e44ec41b582c2302c22782fd000e116c8168b2081c3281c3238361009a28140288a090e2228044498681135a000c2e1881d0dba12143ea81b50485034e0268a050856232c2548a07083a27f405680511412335c19c87d901a6206c43a8a0109e246b437886f3092a105c6b289ff074a27243239379090901460268a0500a227c4070842b2422232a070c05113e20134502842714050146253804d21ce12b450380e102e6280c4cc827d13c601345028cdb0fba20e419a888322e2280426f8051092e27fa028c68f133209f44f1804d140a03840b98cdb0fb2206c2568a07056201441ee83a508fe10e426c857f08f10ac631f861513320134502827d13c626ec19782b10a0205cc8de87d910ea18cc50386e7094e19cc4f842b18c66280c0268a05084e09f44f186151376281c6a489ff092e27c213ec04d04e2) (ReplayFast.packedGroup 6 0x10ec1ee402ba3862ca403b8a3504ea2c541c98113196a039c3cd8955084e00ac3dd40e78226007c1ee84b309462d4c1d287bb10aa270441b883d10361f7c66b899515ea2b34073910e80cf09c400880031652044c58e8cb500ce0376256837880cf2ca413880110006044c58e8cb523860f144aa836b005708248fb830c802309c41c98b2904ea00ac1ea83d31d3e3adc01780dd00224a5c2ad882700ce09fc00d8f0308b23bfc1ce87e30f5e04ac4f082a704f504ae09a8cb5216d0046138802b07aa0f4c74f80dd1d6e0e4c08980bb0ca615440a8812b04fe0ad487987ed0fd21dac3af885f00223c0422a8eff0d0e19943734151878a2ca4089827505ba278449f82a905a6050c20e91f716c503761c982c905960af40c94031891a25fa015cb29022600ac65a82dd057a1b9a015c02b094e0faa015c31b07da12b414c400b895a06ba004d12f017e0e643f2880100123b640e58eb2801344bc05f83990fca200413a80bb005623fc4d8800b007a01147e88fcf1e3a189c2f28d23086e2bac292855f0a320ff488383c3092e307a001c0dd078a007c00180310a96002405f824b0bca3a5409d8f1c817f02ec76d89b11fa500c605d80311e063fa47b289b10c064a5c519833f1f7100c605d854f04963c8c4d88e9e801303741e2801f000600240188e8f04963ae2018c0dd078a007c001800900624a5c2038669017e076478340bf8a960e4c125815904d500c651980bf049605840188e8c817f3abc19f8ea08013152c05d802b001205842e482a1017e199416882d30cde0a6c1628f368013152c1c980bb10de29a496c87e90fca051c005885f1002054494b8009056619ac2f885230a56179430d8f250682189a0a8cf7104963c22004cfeb049609aa001c3930176000c0a8854b06162fec534818f028e19ac00492971fc10c2e7748eb51d2e098e0178160831f152c5fd886f1fbe45943f240dd87262ca4089827501ba2a04001854b04c60f840c78cb51df217944508ee8831f044c1c98a8107c209d42ab80f1097a08540c7853f0b26447c1ff841a84c73b4479d80bf1f95042e8e18b2904c503768e18b2901ba102408582639ab601dc997410b84ea2974131832481bb2ca4085862301ba040425d84ed07c20c2c52c410187260f541e98e6b1e0503768e18b29022607ec6ad8077035a040406e8310821709a41c991c316520ea40b981fb1ab606b406e810a875309d419a8ae7183a47dc1d4440984ea14cc2ab916308c105460a88f3a880f470c594811305ba4b4c09588ac880b022416e43c186b6011c540419393c209fc1cb865282c70ac44fb408781a2021a019c0330b2a36d4241409f813e0f144ab865719ba2da4056928f196a20145948071125a167204fc3c50226321c1e2895716d202b41048ebf080a1bc437c8661013e46b41e0819302c510161e2895716d202b475f8415006a1aca0b0c5e502c10c260898275160231740288c61183a2d0417581ab15920c245d943ff84ea098c2dd43f1822609d41f883e085433f9c74340f184ea03c2045d1bf0b1e29ac91a400d80d2022c8408a811dce013483583f905423d3c002800d045e420a150cfdd008603049d787550fda36aa045d06b20822a04773854f07f23f7402180bf194a3d3c0a382a0801b015c2a883931dce2a04820808b028e0034652408b828e022a1fcc06900073b9c83583d507f2007c20c8c1d241e0464632800287f3420483583d50a9e02ec4d88fdc87eb11bc54043f39ef63c5c1248fb887df0c6c0238a31037e4c6c1d98d9287db000c60e43eb89520f820d4c1a926050d9e02685ba830b0d9c0c241b9904a06e21f4ccab058601521f3c217058644ea1f2ccab057a01521f1c3490ffd0f861f0908b009a044c22543e18956422a1e8cc6d211e0f5c58243cf857a4d2a1e5cc3f17a20bac50843bf8b26063e2ab8e0f241a32ec2db40dd8072044c96980dd031d0ee62548c5e8007316c0019170875b2f142138bc28753255c5b482090226398440c91c306190e86947805909710e661cc886f1d290c2e391830a873f1b6423582ce871b044c1c687ba871f0f2415e82cb096216b40bb89fa871b044c32685a710290e0e08983e28703190c2268e4886f70144079817286f3044c3cd412b807204aa1b9c2c91aa10dbe0028113006a19a42ca92d286d7050c28543618226014219cc2eb14b50cde2338f008667184c5ae43278b3e3442114c84508ca0bd41144323839e07444e3431f962a10845328adf133508f62168aba816332b4489823d016203cc17a805e863b158c2f586d8803b007454c430b8c6a1a441a58b1b0607046436a422f845e16ea17ec3d5017d074e2b381d285f3307c4178339071d0b660878e28858f1c8c5d442618bc21a8437040a384c2028c7a9422b84560d6a130c0a3064d08be1f58096810f0b4c04382f883cf322c4a4842d191104360f389c1224208ba06cc1ef061634f2049c0931b75029648f8809084a07ca04dcf490496411200fc09b04ea02941ee85530a6615a42dd92c71ad614a44d485b924920e0c36083eb0d96447c407848d020e0b741e1863f003e4c64130829e814b11b404dc2750b76036425683a918ca35ac96385330226026c8e18b29081a0ac460d9163014a0b842ab843307a22064386831f1836125c08982751e7640fc4038e3926ae))))) (q (q (q (ReplayFast.packedGroup 6 0x48445b78b8716fe2e0c07b8b84805b2ca40168405002900b600a80b5022600b49d680590dce0022016cb29057a0b7200ac02d165200fc15e82dd005a012406481fb007e0b2c8e1801504e20174134802b0afa29b46a088791c41017601680491d7e00541388055822609d4005841a809300fc15e82cb059200b48e18b29002a09c40e480a9014e02ac0568cab00ba03ac0158a6d00920ed4039853903861154679845707ba106a024c02d007e2ca416482bd2386029c0548cab01d611542ba403f805a2ca400a8271022604449d681c9015208c45948113251e0b8c65a865f1bca06741ee842e805b09c401a80c5007e031401a9395002a09c4089802d06be09a40ad8d83136629b4662402d818a00d400a8271022609d401682fb06b6056c0288b49022609c401682fb06b6031c0d28035016a03140ad8015103233cc07c939500a21ab43328373032200dc024808d02de0a8c05d85a7084e0e3c13685ad09620b941568bb8809302340898b2f05ca255c1138828805b031401a801504e20c6c016834902b630245f6807f04ea0d841758acb03de0bac38a91bb0b4e2e72016d39500fe0054138811304ea0c6c1ad8055039e024c02480bd00ca08ac710802d0cfe29b41b888090e22169c12987a311121f6c35a8cd709ca279a05ec11304ea27bc42a8a271316275466d82ed0fae28a43cf8a6d258a0932024c0550126073c15180c500fe0054138811304ea0c6c0248855028a09a40f280bd044628f412683cb0f3a1e8c3d387db267a052c59f40bd84e200540a2811306e64e5403f80b5063608ac71080bd14da05440ab80ca8127073c01a82710e7e388437c82de809309c402480650455012600a827104ea0124049826f02ae31141758bd8812701240d982a3272a01fc00a8271016a044c13a831b0e22024c0a380cf146a033406840cf819e051c0ab84f5024604aa049c04904e2044c1b98015016a0454049815701ea048e2d38af705d62b52049c1591469012613882a302260dcc063939500fe005405a831b0092048c08a405584e20d6c151811306e6031c01a939500fe005405a831b081e054c0b58e5701260154024811502a2048e0918a3504de05662d380f59f723abc7c283d901ea3dc2091c27503ca06043be87790f461f5c66b8123159a2eb42d38252824707940c0877d0f461ddc41087810ef2044c13a836502461bfc0ac8809188a15f48e083df0806350461d41598e220564129887115ed0566388836504c2179416a8f8282a3044c13a8855028a07940c0877d0ef21e8c3eb8253029631445d885e51f060b4c7b7414b85d645345f34049809202f40a2c33914f502f6089816710aa051c077812b017a0bac0b48be9032a12a41c640bd84ea31446298c470bce12a48db838c8093051c13a80bd01a203bc024814504e604aa0a2c11304ea0e340a285a7095220220a2c4a91b2504ae7668f031e0e0a1c2a48e6e81a328d453b8a530b4e3b341698eb8817b051417582f70e2a02f451a826f019b169c8dd40bd8e2a2ebc3ee877f02261fec0c3804909be06d46798bda8127044c13a809313d6289c4c387fb1431024e089802d04ea024c4f7898b0e3e36ec66d81e909be49c43ec91bb19e6148443a85e504fa1bc433b82e113a9024e08987110b4e094c3d188890fb6024c4be939313cd024e2d3871102262ebc66d89851306490c26f8cf300aa0dc2016ca35133a26543fd89a4802b00b401b8014805b005401d855d04e202d4594866d275a4ca421a82690546017c0498879019a0d6c17d812b005a02f40a583a2817b017c1458ed9202a0eac7e880bd20a900b67a38fd31db6405c82b802d017b083c02180d1050e0e1c05e414b878a02ec2a385e507b607fc42487af150a3b1479888c31f8504ae0a58f48819b07ec1a4836c8127005401d855d086a4ca48e18b2904e2024c1ad81fb0aea204422e80ea8127005401d855d086a470c68f83190df21bec2b783db0745005613880b5002a0026730800900db412c79e8ed31f9a0334824401584e200d40628015007f0af421a835f022214dc0ad8d7a802b02d405d8015209641847e987b31db50056089837300be09d406293951cc209c418d803f0bca024c0e786eb02260dcc13480c7018a00d49ca827104ea0f7425684a7092e0e940958015011a06940a84015806a01fc18d835b002a08ac036806f05c9005618080148257044c13a812a812701fc13a831b081e1334342815302d6288c25684a7060200546248093155505461728478825732f450f8c4901b2332201fced9202a418c01f904881cf398405f904a816b09d42dd932b016a039c1aa82c081cf02d463282710d964cac299801f0226039c09593ad255a0d5c8e1892708f20e840d8412b8aae323c0eb8d4081cf02d4632801f050101de015807701bb12b420d407784d200ac03b887909a6350203bc02b022601dc28587bb084e037203bd1c3165201dc0b9802b04ea08542698d41077e0044089865116a614f41a0882a8057044c015881880cf044c13a88090b820fc420e91f703e500ae089802b00ce321a015c02b00cf3afc05480a700bb1434655402b9652085c8ab82e30a1a1c0421e843b0fe900468e18b29022609d41c982710022000c0338217042a01dc015838305c60b7402e850d22ae0b146ff82b11d7e0f045608dd1063e) (ReplayFast.packedGroup 6 0x244204fc0031241026600189748127000c48d408f8006237a046c00311d5021e00188dc810b000c46d407f800623b203bc00311d101ce001897080db000c4b940678006241a032c003129d0176001893480ab000c472403d800623ba019c003124900ae001892e803f000c49d400f8006254a005c5f7110e1dba004ca310021000e0048003022609c4005800f04d2007c028881906ce1ab4034802b015a496c51e84ad00fe0c22015c003003e044c138881900ca037200fc01f001607ec138800300ca044c37380730cae02b492d8cdd0ab240b200fc0030226002c1388065003e28cc047808d047e382c6da843d0e0218643fa8e1507620a7200fc1fb022e0414408808d0065002e005805d007a019c9908cdd00aa007c5a9813304e2000c0328113087a014424f8011028e00ac02b8e890211019e005806700bb021402ac03d001609c40018055010e195c4e64055807a09c4032827500aa1ffc1924055800609c4005803d1aae0f8400883d907f100f600582710006019402a83f1007a18d40b1405584e2000c0898055095a26ca02ac01f001609c4001811316a6206201ec11304ea069a005c0930cca01b401e83fd00160044001800d07b201542f280770cca007c034805c80ef09c4032811302860854269807723623502049c06d04e20a64001406d807a02b4005801104e2000c089826901260d9c036800d07b20f8442b8051028e015c10b802b25a628f40848071033d01b6005806c81270214001827100ca024c089827503562b9a049c069013d021e03282aa810b09c40018113095a1b9a02ac0bb010a148a01ec00b007a000c02a806d8cca004400683d90006044c07887b1031e01a402892d31d8101561388065087900f6138800300ca0152005c2710006019408982751462011c01e82f90ffe002a01ec271008e28c4001811300da00f41f787011a8223dc134828910f20c4a01ec271022606fc032867905b60bbc17b803d074a09d46c780471462261434a86990d3608cc28f883710364a4404382170a85021e1db87ff174d01b61388a3100da1be437792ba80db09c45188047000600f40368d411c7a272c18b859d238501b637d840b0ba217646e28d370522447a01ec271008e28c4089803d0fea047c38086fb1cbe0fbc6e28a7e807b00f4138806504ea0f7417c403d84e2011c0328275057e4dbc3fa811f18c61bec06a400380d2000c00f806504ea02ec00482711cc200f48e1810b08120c947e5800d206e00442a589b0807b155c00f806501ae4ab4647812c80073984001806504ea02ec004827100da2c5402480c507ba024c134803d20923f3481b8ed30a8e247412380291fea017c0378a3d0a2e062c15f403da25e024c730806d000609d458a80c50132031c1348247007a3b642f18eb2807b00d400480bb0be64b647df803d00de33ec9508517080206e42d5406d810e024c2f280a72091000e13a82711cc20024036912f000602fc58a80870bca029e2f98fd0813300240088fcb001a42ac09d40879db2179476d4073822609d45be880705e24d5a033c63f056101962538283094e00248a4806523ee3afc05480731cc2255c5b4831500cd01ce03280092292129c03983ff1602000c0364065810e3984253827518ba00248a483ff2156019428086eb01274184825854b01cd019601a8e7314b21a440328d78810f12a400491490226206404f807280ff39ac08089dc80e7129c004914907d5017600480bb001a00447ef85c920d901260268c5c802301a40088ec7001a3b4475a82d30092015c1538edf1502152c2e6832107361f8c3d785fd08b23b8a024c011001a4a5c1fa83208023004401c82c3009200342f2920d1dd10126008800d1d6a159c0248edf1c8e0dbc74b404980220b0c9d64011801a004477480491dbe17340b08eb480934eb40088ee905460b147758ed1001a19ac034800d0bca015c76f8a810b9a297c29584be80233b44024801105460b147758069001a3b7c54085cd0341004676892ad275a004476f4049809a01a476f8a810b9a0124332888b058a4ab46f6814c809300340e98eb4807f3a7c1258f02805b3c547a181471d390056928834d02361b62004c02d002a02d40049395006a0314063827104d200fc8a885170a6e0754024805d1ba6349a02ec31d011a04da024c009007e4eb40898373018e02d40628035272a00b400a8049063a14040d286bd097211e41ee80e3091d01260638048807f02d400a802d00120d2c1aa8035018e04cc10b8269254200fc0898c650e4e46c435f81dd01f900fe01a80c7007e125c024c11301f900fe099803501323a241404009807e0824103802d016a044c13a8049275a002414d893f095a050a024c015057a0b2c16482a3007e081c01680b50636012401580110cca1af426f846700ba01cc77983d9096101ce104820704ea17943269171186501767788fa920423f8c0a38086809302d401f820700d2002201fd1c31652005405a80c90152029c138803f05920b2c15e8cab01d6012401584570011012622a86bc807f032413880a9226a00b400a80b502264eb4004800f05360d5c3918691095a044c2318957097900b6138802d016a031401a815b007e0af439f809900e2085c0cf403fa51e0054016939500b2031401a815b02260dcc373811304ea017c028817301e6)) (q (ReplayFast.packedGroup 6 0x1ae072837f006a4e540e181a5006e001435d806b08f204a40a6c14d091606aa094c4af00e312ac096406b83fa00dc00290f702520b7c03580710df21c048e282d708f103960fe80a7000a070c3ba86f10dde00d410d934d04ce14dc09c85170b22039403586b283933eac15a90948387070c1a280968387025c0af8ca70dde045418b41ad955e10b40eb41a7955a065e21681d4802b140c00a4043a606010c35340898d72022412181d104c906562808173032a45ac0f182050416014403e84a9094e125437381a70fb2065c0de8c57085602a20d3cd3d274e072a0cbc1250ee221d444880f303862de443b8b86832b06b40d3819701e2065444941ad894e056a0d3c4fd092a21fc0d384a70c7e366407883fb0462056a0d3c4a7032a40243938521039218fc6cc879702b506563938aa509e6164c0d341939a622eac9c840fd83aa020c03940e7a29203f443f407981ce0d4c0ca80e708d2064c1a991f9151213ec39481fd121a01e40d640e784b2039c280811a84b3208c00a915e81cf450c07840c7818e020c073420181c205ca073c98b0b4e0802063c0c70b4e039a11ec42d009105a612b80d7847a035a026c04d02d101ee026807a8163013405840e9809a03a20c3c04d030d029602680a4827b013409e4257809a2c520b8c04d02e109060268240848f01341d640e1809a0382122c04d04ad08fe0268244846701344fc4165809a0592118c04d0a2902e602680b882b701340ad4159809a05620a2c04d028908be02685068237013408d422b809a25ea113c04d1011088602683f682170134085421f809a429a07cc04d01f10876026913881eb013407a40f1809a03c2073c04d01cd037602680dc841b01344d740c9809a0322104c04d1979081e0268b54817b013405e40bb809a02ea05ac04d01690236026808c840301344c341ff809a2d62039c04d00e501b6026806c80cf01340334065809a01920fdc04d178907ce0268b3a83e3013460a41ef809a2d5a0f6c04d148d07a60268a9e83cf013452b41e5809a2cd20eec04d1991076e02688a683b3013445241d7809a2aca0eac04d1561074e0268b4e8397013464f41c3809a2e120dec04d191506e60268c0482ff01346284175809a32820b5c04d183105860268b5a828701346674099965a1a0c04c412b874a05d2053c04d0256029c51d41299b6a0b7208cc01f15fe020c53d40ef80520e140778118821f403412490a28123043c048400986be002208cc0270251045e08b80691da5045e0a18edb022e04641b34117822e050c1b38eda822f045c76e8ed702863b6c00b85190d3e058474a88030fd220b4277899102fe017c995801082c3050c76d80170a02025a08bced90a96058476b81431db6154c08c8d6d1daa045c74a8ced0fc643449888ebb1b420ff40b5416182c2045e0a181171db5058676c854b1d2a33b43f4882d02863b6c00b8519252e017c4c8869f06cd050e1c98eb31db23b4c0a18005225a05820a1ced31d2a3b641318eb2814f029c2158b8480fb013403e84a7186202de026814280f7215c2ec80b704ca1b6c21f810b064e01ec14a80230432150c14b913a836f023c53a842d036b013453b41b3895a04b20d8c6330e460b1c5368302835f1c640f6400b855e002a06cc2f701b106ae1e38096834f0134100419788a6005a0cac1930379005600a81938a02005a031c36300c50646146913a831f0ca40ed416582ca003a0c5c54f0b61060632d8884821f043c1dd41698a8205a20b5c04d002e129c0ad414f829e0df40cb80ea826f3cf479f8f451d2a3c742a58220820f064c73040b39d3a3c847b08f5717f63d0a018c0a11e2d005e09b846d025a0d9c09b86cb030201340c58017039245b40594017825a0d9c09b804d0aa616e40c092c7043e26a40c586f107ba1e5c0838031228e005c5ba4137825a12b409b40b3816603c209bc04d025a05ac09b806906ce06040c58d6b0aae08040eb818f01e21c1c1a8920d002e006c14f86f107ba041c1d78030831f099c059c04d227e155c6b58159016602dc01883dc831701342948527026d060602689e4825b01340964117809a0602049c11703160bc41738092811721e404540a18142017a015c0ab015200ac4c792188007000c6d24015800600520c6c0030d49062e00183bc8163000c05840e9800603a20c3c00303cd0606001822e814b000c052413d800604f20b8c0030659038600180e080fb000c03e416b800609620b4c00302e1059e00185088173000c05c4163800608720adc003036d0016001800482b3000c5684153800615e20a8c0030319053600185f48297000c15d4145800642620a1c0030b1904de001888a8267000c37a412d8006112a095c00321a9048e00181f0823f000c22040138006004a08dc003122d045e00188c4822b000c64b41138006361a088c00325fd042e00193a28213000c9264105800624e2080c003123d03f60018dac81f3000c35140f58006493a04ac003012902460018090812f000c04b40f1800609da075c0030419039e00188d281c7000c44e40dd800624a206bc00311e10356001890881a3000c48140cf80062412066c00312b503260018958818f000c46b40c5800625b205fc00312bd02f600189608177000c4b540b5800624da056c003129902ae00189508153000c4a440a78006) (ReplayFast.packedGroup 6 0x30408b405b81e2007402c8117094e030403b4059828203c40128009004e016c053835700b20b9c17886910106294c6a9822880b703c40048195042e06cc15e809102cd016608280930bda016201dc25d00720b240a78d1306ed009e00f801d078a0954072800d002200ec01380611fbe025c021805b27590186008801f001a00ec013801d078a09542a380610146362c1288043117a4a5c76040a380c2007c00680110076009c004869f003a0f143178fd680c3003400f80110076009c00481b1003a0f1412a93ad00b6010c03085e501f90186006866b08da3f8202dc01f001a004401d8009036205040a3805b02cd00ee00e83c504aa03947a88f1f0a8e17943c74009803e0954072803b275a00241af86b1001a01847a88f1f03523d2a030c06100760d7c358800d00124eb4053801d04aa025c2d3811905e20bcc06384b70131025e0728a6680c300ec1af86b1001a0024053801f003a018404b80b50146020c0da40a3803a0f1412a80e51ea23c7c2d4878e812f003400f801d078a095417882f300a2148c25b884901fa42fc9818f1e80c305fc17882f300a212dc0a1403b803a12bc030803b003a12b4130403b80c2007400684af095a00ec40c805b80b6015a030c217057a0244030801c80b714341f3823707d100ee008801f003a0f1412a80e50526051c0218fdf018e3c7a012c01f003a0f1412a80e504be00ec04b8103096602bc012855b0432085c05180a703be016c25a852e804b007408184b30076097c2e985d9004a064425580a4820700ec12f85d30bb200740838b5d004a06448f58102804b2d7404b803b003a0f1412a80a7043600241af86b123de0094006805700b6051c153860700863f12083c03b0bb21bcc380855b042e19f40b84097832a175c2e9838b00760074257804e8077176401d806f832a046a01dc25f003e0394311803b0df61c04710835b06be01ec183821704ca2d7201dc25f0df6007c00e80e500de157401d93ad16ba4bcc04b86231c420f6c191409780de15745ae93ad23d6097c2e981910bb2040c00e406f84be176437d86f30e02007c00e80e500de19f43e08097015e041c18b80470a7a00340088bfb1f81041e0e782e3020712bc05240af84be176437d87011c4218ec1da917b19ba029204bc0e500de1f0412f85d90df61bcc00f86231c420714290811a80df097c2ec801f003a0f1407292970ab62d74303806f032a1894544862d1a4e45ec058406f8c0a4a5c072807b22aa011c037862280f70b2c1af406f81ca14f4006801100ae2fec2a5816d028e3f6c78f817b19b1016e06f800d0022015c0148147056a010c7f0404f803a063403d8818804312b400e401f806e00d400e849707ba0444089811f21ea1d9200ec01d003e001401b810b012e066c010812f0fd6013c24d86210339008600f8097034a066c081835504ce0af410b8091006a374c1658005006e0744332810b0042016c003806f04ba0b34264406f803e450c1fd8c830912054202dc0e507920f4402d83cd0d52064a010c035015e01bc0108159029a430a04bc097003f007c081c103014d007e08581d1003e01a400e82cb0ca619ac730401f80d2007408180a7003e0b24165810b057a085c0488e6113c2041c7f182d3048d007e133801d003e040c05384ab032a01a408581d10cca0f3c10b809110323982081c0690216099c0e88e6105e601f2048c50d07ca08dc89d401f803a007c9d6803b0aba11bc2368457057a23cc38086fb0665007e0858e610216039463e83fb2286099c0e88665043e1284131401d84ce042c0e8866501ca007c8a18115003a188c10f8a1504c612841fd401d8216007c08a8e6b0216007c08a81d102b615cc8a182670216074433280e51cea0f2401a8b69044e08fc081801d0121056e08a801f021639ac08a810b01ca151208ac01f2286099c08581d101ca00dc10f8623275a11b425580a3048a19ac006410b84ce056c8a1810b183a074433283e100921c5c00f831b06ea1f5c3cf81150a3204b208ac01f0636088c08a834b0442093a08ac1d10cca099c1f0801f04aa029c0e880490e2e0c6c3328117275a01c408a8195097207dc61189f5251e0dd45748bb6822b039411090611fa6362c825404f806a01bc048401f825a12ac09681d10cca03940ca8267003e013c1f082212086045412c404f84ce0744027800d002215cc0288053016a0bdc63b404f832a099c00f81d10cca013c130811521a5098602387ff076509160e88665032a11bc01b846d21a604e402382890765013e0ca8267003e039408b8e6108de00dc236846721a6017c267804f037d007e0e880a7275a0984122800d067a0cbc00f842b02fd091605386650ae60914028811700a60f5c05a832f206d09860e8866501ca0f845628221208509660ca90d31ce5074612c8260823b09fc4f082a71cc1000615a8000809f051c0298475007900fe072803e804703c415c830f051e0474487825d03c2008c0278ce0827304e40e8426588aa184a131cb69014909860e58261085602aa069c0d3014d070631881c084c30ee40964259895204b2128c0f104aa159c30f4243857a029a118c22504a2063c3ce410f821e3d9a102c58300a1078e257805083a30b3c05341ab895e04b2094c0a302ee19ac1f9800d1c9e42748488273234d039600b819506cd))) (q (q (ReplayFast.packedGroup 6 0x99c045400d80d200140018001001a11c423481c30471003600280210a32000c0728599001a11ac23a8164801b001409c80010042000c0e1800501ca166400c8519061e003405387bd051e099c43c83a70a0a2a6a006c1c3001a039402d400d81ca045c02f82b7208600347e59037031610b409d401981ca188a002c021095a000c0e1800101ca0f1418d8343068e029c0028019060a00cc9d68177006a137c017802b00ed00be117812309be147c41a879f014e4eb403780e502ee0724129802f073600dc15a83f31ee20104757403781ca043c7f580411e0d00d605380e5006a00dc037909f1f6a2744850403781ca275c7a14035814e00d41bd805e806b1464072803500960fcc3358944806b029c28c80e5056a014417a80f304da00f42d381d48067006400092d2803300140018343014e0d1c18d8021095a070c00083c5003211bc235845b251235f4028806b005500660018343000a00841a385190002070c13386d7003100ae1178519172600f437181a7026500660e68d7d014e039444b8201005a0142002c0030686029c1a3837f092e008428c84ad03860004236846908b24a24263855b104e0064697838100a205cc05980830069000e256806100661ca400080e51b3e00ac01b800525f2000c23c8a9b0f820d62015c0210a320184019872901ca0f1401582a306a203fc369846b08ce11541338a6b0c4604a407a402b8002125c010802b095e029c216806900b9018601984af092e0084319863f014e11b40158001085a0176028803586f602a45a180aa8057008428c811b00560144010803526d2125c0e981b903d60ca40aa822500ca06f404e812500c61b940c240338042125c00084af095a048c117805d00660144030936902e627042738833106a1f1c3bc8067010643fc0dc406781ba4a14033406180c2270441b8833106a206c3bc8071017a01cc06e80c90c8e080c948407189ce020c87f8c0080c3023421181e8806700842168021000212bc091805d0b4e1464019808702960caa019c5a7161600ca02ec00f004210b40ba403d835a00f2010c4a70042099c5a64021892e008401a84af02a6014402e809d01590176112832900ba1b942e18063024a082202ec22502aa0ca412d81850f5204845ea87c905ba09e417f4021980600840728c9d04261662010c021006b00040b94021894e1a7c10e8020805705040f14021804202ec13381ef013a020c25681dd0682039411881f103863d441a18f47014e0bd40f14021815a00842d383410d3e125c04184af0002039401580351e4a3a847a38f650cde2fec3368f5a806b0df413380e526324be40e192a10b3a1fc41ae8369057a085c0cf813e805703940088f511fbe410c006803717f641b2010c4ad1935004e00080f1003a129c010803503f200ac0008051009e087400981f700fa1a4c64e839100c23972010c001004203c201ac00101e2007425384f91126046a000c001229200d4096405b8136419201ac0550002452410a8035039e38546a7811a806b000401a81fd26f90156000803504ce0b64000803503fa00ac397877522921bc49be80e5039e05740af82e3047603a43114001869e0d1400082671b9500061338055069e029c01a802b275a00040e8805b05ea01c4028405b83a203943a18e6117fd000602a80e5069e4eb40bb80a7006a05bc1e2805b0346017400091ab022e1d0c72a805f05fa1c2c798400181ca000402582a91e163dd41248f8480ef03948d58117024e3952035c2e700d5017602d81a3069e0d14116889900a200d402a834f275a0d1411682d100ba12b405382f500ed0176072817700b901de37480f480b70d3c9d68055068a0dfc01a81fd00b601dc05c80790e021444171857700722c8203cd3ad03121aea03bc05b05a200d40fc84ad078a0154072834f275a05dc053802b00ba01ae035806f80a20bd4119406b81ca05dc258806b005e0e6c3f2880100de428c7f581991e0d01be07282a91f8e16fc818406b9e6e0aa47b4405d81ca46ac08b8e5503320bf47a2405b806a07e4256834f00aa029c1a2802b01ca129c074874302ca185c07a4055869e0d14015882700360e2402a84ad095e156c9d6861512c6425c0c08497094e03a402881bb07ba03d40c3822f025501562ad93ad252e029c01581d10cca258c84b8181023a41e201ac03500d6039c04a939f0292046a015c02b167203c2015c0790db601ba00ac055002a01140158c6f0fae1e7c02d811a80ab03c49b4811a809f004c21680b7002603c403b81cb050a061a015c141009e03c2009c0f1003a004c05d80b5095a01cc26287d91036125c03980bd252201a49454013815a03c400e84ad016e004c05382f101e2007424b871d028207dc015401381e2007425680b700ba05040fb80f1003a125c009808100a9004e07c80f700250206078801d092e1c740a091430db6457c01583e3020101de24b801c80bb02dc0b780f1003a0cd466d80450fae10843cf805b095a125c06680f701f1016e078914304460932022c04500b303c40f1801c808b03c400e83c500b2045c02d8083010201dc25384ad092e02ec02e80e3018a02fc09280d919820114077407780b60164041810901e20074256849700fa1c84015c0690055016e078801d00b2045c02d84ad092e030402ac08d011e01fc07b805480c3) (ReplayFast.packedGroup 5 0x7fa00dc019085a020c1a08f1f041a079479d82d30f85006628c8168802b10b427381f503fe49cc30b820d002a10a40244015894a081c0d782e903ca2264008c011000a004e253814480230044004c00902790046108812c801300740784007828a00162538027000603c400980050012017c08b801b003e12bc12a80e5078a03ac0038051009e19e4022801100323d1478e8f471e920d6c15e85490f1e159c2d285a705f63cc445f878c800f03c40048025003e1994003804506361ac40238139042a085c01140079e8a3c747a4854904a100162568195095e000c014800301e212bc01380130036001c0ca831b0032085c15e8091008a007c12a80e5078a14b408b8f451e3a3d1c79880051e92152410793030f1e159c2d285f70f22005445588408033004c0018045095e006c0b180f1004e007c1e280a70032088c12687a10f4a1e8c3b8877f0fb600a41ca8241000a36e453a4029809e014200cc0f1228602c2003c19501d603c401280e5002204e456e8019000e029c197833b0662013c4be40078d22085410b877b05220a3c15c8dd521f201d4003856f0a85006e00984af000600a40ca80eb0c66156c0788025003e095431f846d0436006c0158045002201641ab81350112013c12e8cd5046a0e540f0913b091e04da015c0a7065e0cec0db4029802612bc001807b00560042013c0270027000c078801f0025009e0019297095e4b4c0138011005200ae0df84ad094e013c33c4029800600a4072839e8053039422286b0804f4b4c01c80f10c760b2406d819506ae00ec493401981e24da40988a43084208aa008c04501e2007c0138f3a800b039408b8f491e8a3c74002854d1e8d0016078825504a2010c01480a0800712bc00181c30042000407284ad000a003400c847108d211642c49289005605f4102802f014e18e406584e300a20044125802c8033003400280210a3212b400181c3000203942cc801908d6116c944802b005e0134072859901da00ac028822f0246147c41a87790062032c0ab818301060264177809e806318e414a915a805f03941a084e720fa03847a6402b80a200bc17782f5014e18e40184019895a008400180e50b3208bc00680050002048c1e2813904f2006426f846708aa147c41b87bf005600cc31c80a701be0042019c051005e4404018c1e7085a0212017c19700fd00ae0728599045e048c28f88370f7e070c09c827900220cec1a080a70c720144015804b005e00cc789803122663c42019c0830132440404f402f81ca1ce2015c33b0bfe05e40a3803f1d46068474c40118022015c0a380508033000c0028139092e01a423c933524f2)) (q (ReplayFast.packedGroup 4 0x30a004c0070026000c006800522921cd41058009003a090c00f800703a2034c2d380210ae6008a010c02117f1008e07290611fd23ee407d903080430704003401f8092014402980648013001c009800522921cd4105801d0486006c0038117000607440ca80090442169c02882ef050607ec2488956801303947668f031d723c1c2b88eae800b00140a240078012129c0038008803b0a94053401b8596029a00cc05300d9004e009813c800b0014096400d84ce003200ac18f0ec100360788019002a003455e80d502c200842158b46803300340ca8abb001a06540f780cf003a0084006c00d0a3206ca00ac01b002a00645a6401d88562d1200dc01901ae07bc12b8015802a199400281d08033074c25380d108562d02006c0d1085a07fc00680f0802303cc17a8010801b034400a800d085a058200bc34f014d003600d80a719a6014400d80a701a20034177801906a245b40e38519002e18fc56e82e308520014599400d8036029c66980d108520064006823c8037034400e82f5003e006c07980118022017a00fc2a30a3201540b4401d803a14640d5401d81a210b4106401581a203c400a842d0002095a00ac015003710b40f6401581e200542168429095e012200ac015014e006c21681d903b604340f9401b868618e40e1801b085a) (q (ReplayFast.packedGroup 2 0x1c009800903a2000400881728013001425580070026000c002819500123184005800d00320142006c19518c210ac007400b800e00140ca80130006002463081d101ca00348a480170e6a082c06980150ae60074121801b022e3c0c75b8ecb1d5a3c14169839700160cdc778401580da05ac0eb809d002a) (ReplayFast.packedGroup 0 0x70026000c00284ab00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31129 : (runProg 6 (evenMask 217) (s31129,get4 s31129 0) p31129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h82 h84 h86 h88 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,Z7434,(R u1 Z3 1)⟩,⟨(R u79 Z789 79),(R (R Z5024 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1980 40),(R (R Z5672 u38 38) u102 102),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2940 113),(R Z6486 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z255,Z3868,(R Z7730 u116 116),Z255⟩,⟨Z1256,Z5152,Z1256,Z1256⟩,⟨(R Z2211 u44 44),(R (R Z5793 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6706 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z486,(R Z4798 u86 86),Z486,Z486⟩,⟨Z1470,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1470,Z1470⟩,⟨Z2390,(R Z5996 u68 68),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R (R Z4912 u38 38) u102 102),Z692,Z692⟩,⟨(R Z1655 u92 92),(R (R Z5554 u38 38) u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2700,Z6167,Z2700,Z2700⟩,⟨Z3458,Z7096,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7594 u116 116),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),Z5052,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2038 40),Z5712,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2990 u42 42),Z6528,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z4169,Z7851,(R u15 Z315 15)⟩,⟨(R Z1287 u81 81),Z5178,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2275 108),(R (R Z5815 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3182,(R Z6729 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z512,Z4837,Z512,Z512⟩,⟨Z1503,(R Z5411 u86 86),Z1503,Z1503⟩,⟨(R Z2504 u104 104),Z6030,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6928 u83 83),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z715,(R Z4949 u86 86),Z715,Z715⟩,⟨(R u106 Z1753 106),Z5598,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2750,(R (R Z6282 u83 83) u116 116),Z2750,Z2750⟩,⟨Z3530,Z7124,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R (R Z7640 u92 92) u116 116),(R u1 Z90 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5087 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2105 u42 42),Z5738,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3011 106),Z6564,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u40 Z366 40),Z4733,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1321,(R Z5328 u86 86),Z1321,Z1321⟩,⟨Z2303,Z5864,Z2303,Z2303⟩,⟨Z3214,(R Z6784 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z565,Z4863,Z565,Z565⟩,⟨Z1520,(R (R Z5464 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2535 113),Z6088,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z6974 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z738 15),Z4977,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1815,(R (R Z5619 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R Z6338 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3578,(R Z7296 u83 83),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,(R (R Z7685 u92 92) u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1165 88),(R (R Z5129 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2170 106),(R (R Z5760 u38 38) u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3063 127),Z6660,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4759 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u92 92),(R Z5353 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2351,(R Z5943 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z6830 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4891,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5512 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6126,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R Z7031 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z5002,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,Z5648,Z1885,Z1885⟩,⟨(R u40 Z2862 40),Z6446,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3620,(R Z7352 u83 83),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R Z7450 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R (R Z5028 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,(R (R Z5679 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z6492 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3877,(R Z7738 u116 116),(R Z270 u38 38)⟩,⟨Z1262,Z5156,Z1262,Z1262⟩,⟨(R u108 Z2217 108),(R (R Z5803 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),Z6711,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4812,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1480,(R Z5380 u86 86),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6007 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6885 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,Z4919,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5558 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2712 49),(R Z6242 u83 83),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3464,(R Z7107 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,Z7621,(R u1 Z37 1)⟩,⟨Z1027,Z5056,Z1027,Z1027⟩,⟨(R u40 Z2048 40),Z5716,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2995,Z6539,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z331 79),Z4423,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1292,Z5186,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5830,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3194,(R Z6738 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z525 15),Z4846,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1508,(R Z5415 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2514 49),Z6052,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R Z6934 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,Z4954,Z719,Z719⟩,⟨Z1786,Z5603,Z1786,Z1786⟩,⟨Z2771,(R Z6290 u83 83),Z2771,Z2771⟩,⟨Z3538,(R Z7134 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R (R Z7649 u92 92) u116 116),(R u1 Z103 1)⟩,⟨Z1086,Z5103,Z1086,Z1086⟩,⟨(R u106 Z2112 106),Z5747,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3025 63),Z6580,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4740,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u82 Z1331 82),(R Z5339 u86 86),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2319,Z5869,Z2319,Z2319⟩,⟨Z3220,(R Z6808 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4870 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1532,(R (R Z5473 u38 38) u102 102),Z1532,Z1532⟩,⟨(R u49 Z2543 49),Z6094,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R Z6981 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4982 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,(R (R Z5624 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2829,(R Z6402 u92 92),Z2829,Z2829⟩,⟨Z3591,(R Z7331 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3842,Z7691,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5136,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5767,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3082,Z6666,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),Z4764,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R Z5360 u86 86),Z1398,Z1398⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5960 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3242 63),(R Z6837 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4897,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5519,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z7036,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z5008,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z5652,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u24 24),(R Z6452 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3637,(R (R Z7395 u83 83) u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R Z7567 u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5035,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z5700,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6500,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3882,(R Z7766 u116 116),(R Z294 u86 86)⟩,⟨Z1268,(R (R Z5161 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2235,(R (R Z5807 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R Z6716 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z499,(R (R Z4817 u38 38) u102 102),Z499,Z499⟩,⟨Z1494,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6019 u68 68) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),Z6891,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,(R Z4939 u86 86),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5580,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6250 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z7112 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7630 u116 116),(R u1 Z44 1)⟩,⟨Z1048,(R Z5077 u86 86),Z1048,Z1048⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z5721 u38 38) u102 102),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z3002,Z6548,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4589 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,Z5190,Z1300,Z1300⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5835,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3199,(R Z6747 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z544 79),Z4851,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1512,Z5432,Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z6060,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R Z6959 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z723,Z4964,Z723,Z723⟩,⟨Z1798,Z5607,Z1798,Z1798⟩,⟨Z2781,(R Z6304 u92 92),Z2781,Z2781⟩,⟨Z3555,Z7151,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3799,(R (R Z7657 u92 92) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1100 u24 24),Z5114,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2122,Z5751,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6596,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4747,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1341,Z1341⟩,⟨Z2338,Z5878,Z2338,Z2338⟩,⟨Z3224,(R (R Z6818 u68 68) u92 92),Z3224,Z3224⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4874 u38 38) u102 102),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1539,(R (R Z5479 u38 38) u102 102),Z1539,Z1539⟩,⟨(R u49 Z2549 49),Z6100,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,Z6990,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z748 79),Z4988,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,Z5631,Z1828,Z1828⟩,⟨(R u127 Z2846 127),Z6412,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3596,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,Z7701,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5140,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5780,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3094 u44 44),Z6672,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z470,(R Z4784 u86 86),Z470,Z470⟩,⟨Z1406,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1406,Z1406⟩,⟨(R u106 Z2375 106),(R Z5978 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3249 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z678,Z4901,Z678,Z678⟩,⟨Z1606,Z5538,Z1606,Z1606⟩,⟨Z2658,Z6155,Z2658,Z2658⟩,⟨Z3434,(R Z7066 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5012 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,Z5659,Z1913,Z1913⟩,⟨Z2912,(R Z6462 u92 92),Z2912,Z2912⟩,⟨Z3644,Z7422,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7577 u92 92),(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5048,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2029,Z5706,Z2029,Z2029⟩,⟨(R Z2986 u42 42),Z6520,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3973,(R Z7794 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1282 u81 81),Z5166,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5811 u38 38) u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6721 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4825,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1499,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1499,Z1499⟩,⟨Z2454,(R Z6024 u68 68),Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z6899,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,(R (R (R Z4943 u38 38) u86 86) u102 102),Z710,Z710⟩,⟨(R Z1735 u38 38),Z5587,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6260 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R Z7117 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3762,(R Z7634 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1069,(R Z5083 u86 86),Z1069,Z1069⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨Z3006,(R Z6559 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z349,(R (R Z4617 u38 38) u102 102),Z349,Z349⟩,⟨(R Z1309 u18 18),(R Z5317 u86 86),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u108 Z2293 108),Z5855,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3210,(R (R Z6777 u68 68) u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4857,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5443,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6970,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),Z4969,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,Z5614,Z1809,Z1809⟩,⟨(R (R Z2802 u86 86) u102 102),Z6316,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3564,(R Z7170 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3813,(R (R Z7675 u92 92) u116 116),(R Z165 u20 20)⟩,⟨Z1148,Z5125,Z1148,Z1148⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5756 u38 38) u102 102),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6620 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4754,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5349 u86 86),Z1364,Z1364⟩,⟨Z2344,Z5915,Z2344,Z2344⟩,⟨Z3228,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z634 15),Z4880,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1548 u86 86),Z5506,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2575 113),Z6112,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z6998 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4993 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1837 40),Z5644,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2852 127),(R Z6440 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R Z7347 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3862,Z7721,(R u65 Z238 65)⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨(R u106 Z2187 106),Z5787,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3100 108),Z6700,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1418 u20 20),(R Z5369 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u106 Z2381 106),(R Z5990 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3253 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4907,Z688,Z688⟩,⟨(R Z1630 u24 24),(R (R Z5542 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u20 20),(R Z6160 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3452,Z7071,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z785 79),Z5019,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1922 u102 102),(R (R Z5663 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),(R Z6479 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3661,(R Z7430 u92 92),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7440,(R u1 Z4 1)⟩,⟨(R u79 Z790 79),(R (R Z5025 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1981 40),(R (R Z5676 u38 38) u102 102),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2943 113),(R Z6488 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z3873,(R Z7731 u116 116),Z261⟩,⟨Z1257,Z5153,Z1257,Z1257⟩,⟨(R Z2212 u44 44),(R (R Z5794 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6707 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z488,(R (R Z4804 u38 38) u102 102),Z488,Z488⟩,⟨Z1471,(R Z5374 u86 86),Z1471,Z1471⟩,⟨(R u106 Z2393 106),(R Z5998 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3258 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,Z4916,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5555 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),Z6168,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,(R Z7104 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3737,Z7595,(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,Z5053,Z1023,Z1023⟩,⟨(R u40 Z2039 40),Z5713,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2991 u42 42),Z6532,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4263 u86 86),(R Z7852 u116 116),(R u15 Z318 15)⟩,⟨Z1288,Z5183,Z1288,Z1288⟩,⟨(R u108 Z2276 108),(R (R Z5816 u38 38) u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3183,(R Z6730 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z518 15),Z4838,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z5412 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,(R Z4950 u86 86),Z716,Z716⟩,⟨(R Z1761 u102 102),(R (R Z5599 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2753,(R (R Z6284 u83 83) u116 116),Z2753,Z2753⟩,⟨Z3531,(R Z7125 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7641 u92 92),(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),Z5092,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2107 u42 42),Z5743,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3013,Z6566,Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),(R Z4735 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u82 Z1322 82),(R Z5329 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2304,Z5865,Z2304,Z2304⟩,⟨Z3216,(R (R Z6790 u68 68) u116 116),Z3216,Z3216⟩⟩,⟨⟨Z567,Z4866,Z567,Z567⟩,⟨Z1527,Z5468,Z1527,Z1527⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6090 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3325,(R Z6978 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z4979,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R (R Z5621 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6340 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3579,(R (R Z7320 u83 83) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R (R Z7686 u92 92) u116 116),(R u1 Z201 1)⟩,⟨Z1171,Z5130,Z1171,Z1171⟩,⟨(R u106 Z2171 106),Z5762,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3068,(R Z6662 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5354 u38 38) u86 86) u102 102),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2352,(R Z5954 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z6833 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4892,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5513,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6128,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,Z7032,Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R Z5003 u38 38) u102 102),Z758,Z758⟩,⟨(R Z1892 u38 38),Z5649,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2865 40),Z6447,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3632,(R (R Z7359 u83 83) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3694,(R Z7458 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),Z5032,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z5682,Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6494,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3879,Z7739,(R Z272 u38 38)⟩,⟨Z1264,(R (R Z5157 u38 38) u102 102),Z1264,Z1264⟩,⟨(R u108 Z2219 108),(R (R Z5804 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),Z6712,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z496,Z4813,Z496,Z496⟩,⟨Z1481,(R Z5381 u86 86),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6888,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4920,Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5562,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6244 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,(R Z7108 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,Z7622,(R u1 Z39 1)⟩,⟨Z1038,(R Z5074 u86 86),Z1038,Z1038⟩,⟨(R u40 Z2049 40),(R (R Z5717 u38 38) u102 102),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z2997 106),Z6540,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4539,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1294,Z5187,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5832,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3195,(R Z6744 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),Z4848,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,(R Z5416 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2515 49),(R Z6054 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),Z6936,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z720,Z4955,Z720,Z720⟩,⟨Z1788,Z5604,Z1788,Z1788⟩,⟨(R Z2774 u38 38),(R Z6291 u83 83),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3539,Z7135,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7650 u92 92),(R u1 Z104 1)⟩,⟨Z1096,Z5104,Z1096,Z1096⟩,⟨(R u106 Z2113 106),Z5748,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3031 63),(R Z6591 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z406,(R (R Z4742 u38 38) u102 102),Z406,Z406⟩,⟨(R u82 Z1332 82),(R Z5340 u86 86),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2321,Z5870,Z2321,Z2321⟩,⟨Z3221,(R (R Z6815 u68 68) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4871 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1533,(R (R Z5476 u38 38) u102 102),Z1533,Z1533⟩,⟨(R u49 Z2544 49),Z6096,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z6982,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),Z4983,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,Z5628,Z1822,Z1822⟩,⟨(R u127 Z2834 127),(R Z6404 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3593,(R (R Z7332 u83 83) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R Z7694 u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5137,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5774,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3086,Z6667,Z3086,Z3086⟩⟩,⟨⟨Z455,Z4765,Z455,Z455⟩,⟨Z1400,(R Z5361 u86 86),Z1400,Z1400⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5966 u68 68) u83 83),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),(R Z6838 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4898,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5531,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6140,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R (R Z7056 u83 83) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z5009,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,Z5653,Z1897,Z1897⟩,⟨(R u88 Z2889 88),(R Z6454 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3639,(R Z7397 u83 83),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R Z7572 u92 92),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5042,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),Z5701,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6504,Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),Z3883,(R Z7767 u116 116),(R Z295 u102 102)⟩,⟨Z1271,(R (R Z5162 u38 38) u102 102),Z1271,Z1271⟩,⟨Z2241,(R (R Z5808 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z6718 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4818,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1495,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6020 u68 68) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z6895,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z706,(R Z4940 u86 86),Z706,Z706⟩,⟨Z1712,Z5581,Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R Z6252 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3503,(R Z7114 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7631 u116 116),(R u65 Z66 65)⟩,⟨Z1063,(R Z5078 u86 86),Z1063,Z1063⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z5722 u38 38) u102 102),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u106 Z3003 106),Z6555,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4605 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,Z5191,Z1301,Z1301⟩,⟨(R u108 Z2285 108),Z5836,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3200,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z545 79),Z4853,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1513,Z5433,Z1513,Z1513⟩,⟨(R u113 Z2525 113),Z6062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z6960,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4966,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,(R (R Z5608 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2790,Z6310,Z2790,Z2790⟩,⟨Z3559,Z7162,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z159,Z3800,(R Z7663 u92 92),Z159⟩,⟨(R (R Z1102 u18 18) u24 24),Z5116,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2135,Z5752,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6608,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4748,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z5346 u86 86),Z1343,Z1343⟩,⟨Z2341,Z5882,Z2341,Z2341⟩,⟨Z3225,(R (R Z6819 u68 68) u92 92),Z3225,Z3225⟩⟩,⟨⟨Z618,(R (R Z4875 u38 38) u102 102),Z618,Z618⟩,⟨Z1542,(R (R Z5480 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2572 113),(R Z6106 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z6991,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z4989,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1830 40),Z5638,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2847 127),Z6420,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R (R Z7341 u83 83) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R Z7702 u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5143,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2179 106),Z5782,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3095 u44 44),(R Z6691 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z471,(R Z4786 u86 86),Z471,Z471⟩,⟨Z1407,(R Z5365 u86 86),Z1407,Z1407⟩,⟨Z2377,(R Z5980 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z6846 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z680,Z4902,Z680,Z680⟩,⟨(R Z1627 u24 24),Z5539,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩,⟨Z3437,(R Z7067 u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z766 15),Z5013,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),Z5660,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2914 49),(R Z6464 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3645,(R Z7423 u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7584,(R u65 Z21 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5049,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u40 Z2035 40),Z5707,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2987,(R Z6522 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3975,(R Z7795 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1283 u81 81),Z5167,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5812 u38 38) u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6722 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4827,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1500,(R Z5393 u86 86),Z1500,Z1500⟩,⟨(R u40 Z2468 40),(R Z6026 u68 68),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3271 63),Z6900,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z711,(R Z4944 u86 86),Z711,Z711⟩,⟨(R Z1736 u42 42),Z5593,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),(R Z6264 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,Z7118,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3763,(R Z7635 u92 92),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5084 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2096,Z5729,Z2096,Z2096⟩,⟨(R u106 Z3007 106),(R Z6560 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z353,(R (R Z4620 u38 38) u102 102),Z353,Z353⟩,⟨Z1311,(R Z5323 u86 86),Z1311,Z1311⟩,⟨Z2300,Z5856,Z2300,Z2300⟩,⟨Z3211,(R (R Z6781 u68 68) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z556 79),Z4858,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,Z5451,Z1517,Z1517⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z6971 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4970 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z5615,Z1812,Z1812⟩,⟨(R (R Z2803 u86 86) u102 102),Z6326,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3566,(R Z7171 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3817,(R (R Z7682 u92 92) u116 116),(R Z166 u20 20)⟩,⟨(R Z1153 u24 24),Z5126,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5757 u38 38) u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3057 127),Z6624,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4755,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R Z5350 u86 86),Z1366,Z1366⟩,⟨Z2345,Z5922,Z2345,Z2345⟩,⟨Z3229,(R (R Z6827 u68 68) u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),Z4881,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1550 u86 86),Z5507,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6120,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3376,Z6999,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),Z4998,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z1846 108),Z5645,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2855,Z6442,Z2855,Z2855⟩,⟨Z3617,(R Z7349 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3863,(R Z7727 u116 116),(R u65 Z239 65)⟩,⟨Z1236,Z5147,Z1236,Z1236⟩,⟨Z2203,(R (R Z5790 u38 38) u102 102),Z2203,Z2203⟩,⟨(R u108 Z3109 108),(R Z6702 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4791 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1447,(R Z5370 u86 86),Z1447,Z1447⟩,⟨Z2384,(R Z5991 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z6854 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4908,Z689,Z689⟩,⟨(R Z1631 u24 24),Z5550,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2671 u20 20),Z6162,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3454,(R Z7079 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z786 79),Z5020,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z5667,Z1923,Z1923⟩,⟨(R u49 Z2930 49),(R Z6480 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3663,(R (R Z7431 u92 92) u116 116),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7443,(R u1 Z5 1)⟩,⟨(R u79 Z791 79),(R (R Z5026 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1983 40),(R (R Z5677 u38 38) u102 102),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2946 113),(R Z6490 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,Z3874,Z7732,Z268⟩,⟨Z1259,Z5154,Z1259,Z1259⟩,⟨(R Z2214 u44 44),(R (R Z5795 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3136 63),(R Z6708 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z491,Z4809,Z491,Z491⟩,⟨Z1478,(R Z5377 u86 86),Z1478,Z1478⟩,⟨(R Z2398 u102 102),(R Z6000 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3259 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4917,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5556 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6234 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,Z7105,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7596,Z35⟩,⟨Z1025,Z5054,Z1025,Z1025⟩,⟨(R u40 Z2040 40),Z5714,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2992,Z6535,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),Z4357,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,Z5184,Z1289,Z1289⟩,⟨(R u108 Z2277 108),Z5824,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3188,(R (R Z6736 u68 68) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4840 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1505,(R Z5413 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2511 49),(R Z6038 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z6930 u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z717,(R Z4951 u86 86),Z717,Z717⟩,⟨Z1765,Z5600,Z1765,Z1765⟩,⟨Z2757,(R Z6286 u83 83),Z2757,Z2757⟩,⟨Z3533,Z7126,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7642 u92 92),(R u1 Z92 1)⟩,⟨Z1084,(R (R Z5093 u38 38) u102 102),Z1084,Z1084⟩,⟨(R Z2108 u42 42),Z5744,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,Z6567,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),Z4737,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u82 Z1323 82),(R Z5330 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2314,Z5867,Z2314,Z2314⟩,⟨Z3217,(R (R Z6806 u68 68) u92 92),Z3217,Z3217⟩⟩,⟨⟨Z577,Z4867,Z577,Z577⟩,⟨Z1529,Z5469,Z1529,Z1529⟩,⟨Z2541,(R Z6091 u116 116),Z2541,Z2541⟩,⟨Z3326,(R (R Z6979 u92 92) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),Z4980,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R (R Z5622 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u63 Z2824 63),Z6344,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3581,(R Z7321 u83 83),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3832,(R Z7687 u92 92),(R u1 Z206 1)⟩,⟨(R Z1181 u83 83),Z5134,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2172 106),Z5763,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3071,(R Z6663 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),Z4762,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5355 u86 86),Z1395,Z1395⟩,⟨Z2358,(R Z5956 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6835 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4893,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5517,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6130,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,(R Z7034 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z759 15),Z5004,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5650,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2871 40),Z6448,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3633,(R Z7360 u83 83),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R Z7487 u116 116),(R u1 Z9 1)⟩,⟨Z810,Z5033,Z810,Z810⟩,⟨Z2016,Z5693,Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6495,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,Z3880,Z7740,Z275⟩,⟨Z1265,(R (R Z5159 u38 38) u102 102),Z1265,Z1265⟩,⟨(R u108 Z2223 108),(R (R Z5805 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3152 127),(R Z6713 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z497,Z4815,Z497,Z497⟩,⟨Z1482,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6016 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z6889 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z703,(R Z4937 u86 86),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5563,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6246 u83 83) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,(R Z7109 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,Z7628,(R u1 Z40 1)⟩,⟨Z1039,(R Z5075 u86 86),Z1039,Z1039⟩,⟨(R u40 Z2050 40),(R (R Z5719 u38 38) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2998,Z6546,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4556 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,Z5188,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5833,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3196,(R (R Z6745 u68 68) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z539 79),Z4849,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,(R Z5417 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6056 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),(R Z6943 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z721,(R (R Z4957 u38 38) u102 102),Z721,Z721⟩,⟨Z1796,Z5605,Z1796,Z1796⟩,⟨(R Z2776 u38 38),(R Z6292 u83 83),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3540,Z7136,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R Z7651 u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5106 u38 38) u102 102),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2115 106),Z5749,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3036 63),(R Z6592 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4743,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u82 Z1334 82),(R Z5341 u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2326,Z5871,Z2326,Z2326⟩,⟨Z3222,(R Z6816 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4872 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1536,(R (R Z5477 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z6988,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),Z4986,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1824 40),Z5629,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2837 127),Z6408,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3594,(R (R Z7333 u83 83) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3848,Z7695,(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),Z5138,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5775,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3089,Z6668,Z3089,Z3089⟩⟩,⟨⟨Z459,Z4766,Z459,Z459⟩,⟨Z1401,(R Z5362 u86 86),Z1401,Z1401⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5968 u68 68) u83 83),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),(R Z6839 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4899,Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5532,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6146,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z7057 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z5010,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R (R Z5654 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u88 Z2900 88),(R Z6456 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3641,(R Z7411 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R Z7575 u92 92) u116 116),(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5045,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R Z2027 u104 104),Z5702,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z6510,Z2965,Z2965⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3885,Z7768,(R (R Z296 u86 86) u102 102)⟩,⟨Z1273,(R (R Z5163 u38 38) u102 102),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5809 u38 38) u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3163 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4822,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1496,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6022 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z6897,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z708,(R Z4941 u86 86),Z708,Z708⟩,⟨(R (R Z1733 u38 38) u42 42),Z5583,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R Z6255 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R (R Z7115 u92 92) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3759,Z7632,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1064,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1064,Z1064⟩,⟨(R u40 Z2055 40),(R (R Z5723 u38 38) u102 102),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3004,Z6556,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4608 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,Z5192,Z1304,Z1304⟩,⟨(R u108 Z2286 108),Z5853,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3201,(R (R Z6768 u68 68) u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4855,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,Z5440,Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z6063,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R Z6968 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4967,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1800,Z5609,Z1800,Z1800⟩,⟨(R Z2800 u102 102),Z6311,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3560,Z7168,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3810,(R (R Z7664 u92 92) u116 116),(R Z162 u20 20)⟩,⟨Z1129,(R (R Z5118 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5753 u38 38) u102 102),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3050 127),Z6616,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4749,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1345,(R Z5347 u86 86),Z1345,Z1345⟩,⟨Z2342,(R Z5890 u83 83),Z2342,Z2342⟩,⟨Z3226,(R (R Z6821 u68 68) u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z621 15),Z4877,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1545,Z5496,Z1545,Z1545⟩,⟨(R u113 Z2573 113),(R Z6108 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z6992,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),Z4990,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1831 40),Z5639,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2849 127),Z6436,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R (R Z7342 u83 83) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,Z7703,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5144,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2180 106),Z5785,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3096 u44 44),(R Z6692 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z480,(R Z4788 u86 86),Z480,Z480⟩,⟨Z1410,(R Z5367 u86 86),Z1410,Z1410⟩,⟨Z2378,(R (R Z5982 u68 68) u92 92),Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R Z6847 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z684,Z4903,Z684,Z684⟩,⟨(R Z1628 u24 24),Z5540,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2668,(R Z6158 u116 116),Z2668,Z2668⟩,⟨Z3439,Z7069,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z767 15),Z5017,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),Z5661,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6470 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3647,(R Z7424 u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7586,(R u65 Z24 65)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨(R u40 Z2036 40),(R (R Z5708 u38 38) u102 102),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2988 u42 42),(R Z6524 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4033,(R Z7840 u116 116),(R u15 Z308 15)⟩,⟨(R Z1285 u81 81),Z5168,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2273 108),(R (R Z5813 u38 38) u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3175,(R Z6727 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z505 106),Z4828,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1501,(R Z5395 u86 86),Z1501,Z1501⟩,⟨(R u40 Z2469 40),(R Z6027 u68 68),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3272 63),(R (R Z6920 u83 83) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z712,(R Z4947 u86 86),Z712,Z712⟩,⟨(R (R Z1737 u38 38) u42 42),Z5595,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2744 113),(R Z6272 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3527,Z7119,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7637 u92 92),Z88⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5085 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2102,Z5730,Z2102,Z2102⟩,⟨(R u106 Z3008 106),Z6562,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z354,Z4696,Z354,Z354⟩,⟨(R u82 Z1319 82),(R Z5326 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2301,Z5857,Z2301,Z2301⟩,⟨Z3212,(R Z6782 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4859 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,(R (R Z5455 u38 38) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2532 113),Z6078,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z6972 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),Z4975,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z5616,Z1813,Z1813⟩,⟨(R (R Z2804 u86 86) u102 102),Z6328,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3572,Z7172,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3820,(R Z7683 u92 92),(R Z167 u20 20)⟩,⟨(R u88 Z1158 88),Z5127,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2167 106),(R (R Z5758 u38 38) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3061 127),Z6628,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5351 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2347,Z5930,Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4889,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1551 u86 86),Z5510,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6122 u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3378,Z7000,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z5000,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5646,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2859,Z6444,Z2859,Z2859⟩,⟨Z3618,(R (R Z7350 u83 83) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z244,Z3864,Z7728,Z244⟩,⟨Z1241,(R (R Z5148 u38 38) u102 102),Z1241,Z1241⟩,⟨Z2204,(R (R Z5791 u38 38) u102 102),Z2204,Z2204⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6703 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4795 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1452,(R Z5371 u86 86),Z1452,Z1452⟩,⟨(R u106 Z2386 106),(R Z5992 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3255 127),(R Z6855 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,Z4910,Z690,Z690⟩,⟨(R u88 Z1646 88),(R (R Z5551 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2672 u20 20),Z6164,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3455,Z7081,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5021 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z5668,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3665,(R Z7432 u92 92),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z7444,(R u1 Z6 1)⟩,⟨(R u79 Z792 79),(R (R Z5027 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1989,(R (R Z5678 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z6491 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3875,Z7737,(R Z269 u38 38)⟩,⟨Z1260,Z5155,Z1260,Z1260⟩,⟨Z2215,(R (R Z5802 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u63 Z3138 63),Z6710,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4810,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1479,(R Z5378 u86 86),Z1479,Z1479⟩,⟨Z2401,(R Z6006 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z6883 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,Z4918,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5557 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6236 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z7106,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7611,(R u1 Z36 1)⟩,⟨Z1026,Z5055,Z1026,Z1026⟩,⟨(R u40 Z2047 40),Z5715,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u106 Z2994 106),Z6538,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4359,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1291,Z5185,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5828,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3189,(R Z6737 u68 68),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z524 15),Z4843,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1507,(R Z5414 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2512 49),(R Z6040 u83 83),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3293 127),(R Z6931 u83 83),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z718,Z4953,Z718,Z718⟩,⟨Z1770,Z5602,Z1770,Z1770⟩,⟨Z2768,(R Z6288 u83 83),Z2768,Z2768⟩,⟨Z3536,Z7127,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7643 u92 92),(R u1 Z100 1)⟩,⟨Z1085,Z5099,Z1085,Z1085⟩,⟨(R u106 Z2110 106),Z5746,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3024 63),Z6568,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4738,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1324,(R (R (R Z5331 u38 38) u86 86) u102 102),Z1324,Z1324⟩,⟨Z2318,Z5868,Z2318,Z2318⟩,⟨Z3218,(R Z6807 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z579,(R (R Z4868 u38 38) u102 102),Z579,Z579⟩,⟨Z1530,Z5472,Z1530,Z1530⟩,⟨(R u49 Z2542 49),(R Z6092 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z6980 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4981,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1819 40),(R (R Z5623 u38 38) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u63 Z2826 63),Z6348,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,(R Z7330 u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3837,Z7688,(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5135,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5764,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3073,(R Z6664 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),Z4763,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,(R Z5359 u86 86),Z1397,Z1397⟩,⟨Z2364,(R Z5958 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4894,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5518,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6132,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z7035 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),Z5007,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),Z5651,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2873 40),(R Z6450 u92 92),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3635,(R Z7368 u83 83),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3697,Z7488,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5034,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,Z5698,Z2019,Z2019⟩,⟨(R u113 Z2956 113),Z6496,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,Z3881,(R Z7763 u116 116),Z284⟩,⟨Z1267,(R (R Z5160 u38 38) u102 102),Z1267,Z1267⟩,⟨(R u108 Z2224 108),(R (R Z5806 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3153 127),(R (R Z6715 u68 68) u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4816,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1490,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6018 u68 68) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z6890,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z4938 u86 86),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z7110 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,Z7629,(R u1 Z42 1)⟩,⟨Z1046,(R Z5076 u86 86),Z1046,Z1046⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R Z5720 u38 38) u102 102),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u106 Z3001 106),Z6547,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4576,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,Z5189,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5834,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3197,(R Z6746 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4850 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1511,Z5431,Z1511,Z1511⟩,⟨(R u49 Z2520 49),Z6058,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3297 127),Z6945,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z722,Z4963,Z722,Z722⟩,⟨Z1797,Z5606,Z1797,Z1797⟩,⟨(R Z2778 u38 38),(R Z6302 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3553,Z7144,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R Z7656 u92 92),(R u65 Z129 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5111,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2116 106),Z5750,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),Z6595,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4745,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1337 u92 92),(R Z5342 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2329,Z5872,Z2329,Z2329⟩,⟨Z3223,(R Z6817 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4873 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1538,(R (R Z5478 u38 38) u102 102),Z1538,Z1538⟩,⟨(R u49 Z2547 49),Z6099,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,(R Z6989 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),Z4987,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1825 40),Z5630,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2840 127),Z6410,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,(R (R Z7334 u83 83) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3854,Z7696,(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R (R Z5139 u38 38) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5779,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3093,Z6670,Z3093,Z3093⟩⟩,⟨⟨Z460,Z4767,Z460,Z460⟩,⟨Z1404,(R Z5363 u86 86),Z1404,Z1404⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5970 u68 68),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),(R Z6844 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4900,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5533 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6148,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3433,(R (R Z7065 u83 83) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),Z5011,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,Z5655,Z1912,Z1912⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6458 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3642,Z7412,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R Z7576 u92 92),(R u65 Z19 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z5047,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z2028 u104 104),Z5704,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z6512,Z2978,Z2978⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3886,(R Z7791 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1274,(R (R Z5164 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5810 u38 38) u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3164 127),(R Z6720 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z502,Z4823,Z502,Z502⟩,⟨Z1497,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6023 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6898 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z709,(R Z4942 u86 86),Z709,Z709⟩,⟨(R (R Z1734 u38 38) u42 42),Z5585,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6256 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R Z7116 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7633 u92 92),(R u65 Z68 65)⟩,⟨Z1065,(R Z5080 u86 86),Z1065,Z1065⟩,⟨(R u40 (R Z2056 u38 38) 40),(R (R Z5724 u38 38) u102 102),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u106 Z3005 106),(R Z6558 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4613 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,(R Z5314 u86 86),Z1307,Z1307⟩,⟨(R u108 Z2288 108),Z5854,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3208,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),Z4856,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,Z5442,Z1515,Z1515⟩,⟨(R u113 Z2527 113),Z6064,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z6969,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4968,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,Z5613,Z1808,Z1808⟩,⟨(R Z2801 u86 86),Z6312,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3561,Z7169,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R Z7665 u92 92),(R Z164 u20 20)⟩,⟨Z1141,Z5124,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5755 u38 38) u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6619 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4750,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1349,(R Z5348 u86 86),Z1349,Z1349⟩,⟨Z2343,Z5914,Z2343,Z2343⟩,⟨Z3227,(R (R Z6825 u68 68) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z622 15),Z4878,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1547 u86 86),Z5503,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6110,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3372,Z6997,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4991,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨(R u127 Z2850 127),(R Z6438 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R Z7343 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,Z7708,(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5145,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2182 106),Z5786,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3097 u44 44),Z6696,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4789 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1413,(R Z5368 u86 86),Z1413,Z1413⟩,⟨(R u106 Z2380 106),(R Z5986 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3252 127),(R Z6852 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z686,(R Z4905 u86 86),Z686,Z686⟩,⟨Z1629,Z5541,Z1629,Z1629⟩,⟨(R Z2669 u20 20),(R Z6159 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,(R Z7070 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z768 15),Z5018,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),Z5662,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6472 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3651,(R Z7425 u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,Z7587,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5051,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2037 40),Z5709,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2989 u42 42),Z6526,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4059 u86 86),(R Z7849 u116 116),(R u15 Z309 15)⟩,⟨(R Z1286 u81 81),Z5169,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u108 Z2274 108),(R (R Z5814 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,(R (R Z6728 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z506,Z4836,Z506,Z506⟩,⟨Z1502,(R Z5408 u86 86),Z1502,Z1502⟩,⟨(R Z2477 u44 44),(R Z6028 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3273 63),(R Z6921 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R Z4948 u86 86),Z714,Z714⟩,⟨(R u106 Z1752 106),Z5596,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),(R Z6280 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,Z7120,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R Z7639 u92 92),(R u1 Z89 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5086 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2104 u42 42),Z5731,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),Z6563,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z364,Z4719,Z364,Z364⟩,⟨Z1320,(R Z5327 u86 86),Z1320,Z1320⟩,⟨Z2302,Z5863,Z2302,Z2302⟩,⟨Z3213,(R Z6783 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z562,Z4862,Z562,Z562⟩,⟨Z1519,Z5463,Z1519,Z1519⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z6973 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),Z4976,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1814,(R (R Z5617 u38 38) u102 102),Z1814,Z1814⟩,⟨(R (R Z2805 u86 86) u102 102),Z6336,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3575,(R (R Z7295 u83 83) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R Z7684 u92 92),Z194⟩,⟨(R u88 Z1159 88),Z5128,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2168 106),(R (R Z5759 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4757,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5352 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2348,(R Z5942 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R Z6829 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4890,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1552 u86 86),Z5511,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2594,(R Z6124 u92 92),Z2594,Z2594⟩,⟨Z3380,(R Z7006 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),Z5001,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,Z5647,Z1871,Z1871⟩,⟨Z2860,Z6445,Z2860,Z2860⟩,⟨Z3619,(R Z7351 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z3866,Z7729,Z247⟩,⟨Z1254,Z5149,Z1254,Z1254⟩,⟨(R Z2210 u44 44),(R (R Z5792 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,(R Z6704 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z485 u42 42),(R Z4797 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1468,(R Z5372 u86 86),Z1468,Z1468⟩,⟨(R u106 Z2387 106),(R Z5994 u68 68),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3256 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4911,Z691,Z691⟩,⟨(R u88 Z1647 88),(R (R Z5553 u38 38) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2673 u20 20),Z6166,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3456,(R Z7095 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5023 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1978 40),Z5671,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2935,(R (R Z6484 u92 92) u116 116),Z2935,Z2935⟩,⟨Z3666,(R Z7433 u92 92),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31129 ok31129)
