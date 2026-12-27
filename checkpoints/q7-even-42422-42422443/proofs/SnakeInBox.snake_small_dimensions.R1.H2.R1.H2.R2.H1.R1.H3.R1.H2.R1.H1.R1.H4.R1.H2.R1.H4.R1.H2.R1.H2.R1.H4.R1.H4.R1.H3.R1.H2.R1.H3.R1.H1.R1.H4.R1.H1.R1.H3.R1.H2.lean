import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s21161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113254932480028) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 778276) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 16375513124) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 13490069641) (lf 524328) (lf 13490069641) (lf 13490069641)) (node (lf 11953940561512800755778) (lf 666607512983797768) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803273) (lf 882806687940509752) (lf 136905372803273) (lf 136905372803273)) (lf 3293523)) (node (node (lf 1220741) (lf 112162400469046) (lf 1220741) (lf 1220741)) (node (lf 129206375243915) (lf 1044909887589253128) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846315731) (lf 127558113624156) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 6509830161) (lf 113263388508236) (lf 6509830161) (lf 6509830161)) (node (lf 66526963769431) (lf 882786895388770324) (lf 66526963769431) (lf 66526963769431)) (lf 1056879) (lf 14362894422))) (node (node (node (lf 1597575) (lf 131948912050204) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 1004411580500721714) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 97867675353126) (lf 7047258149) (lf 7047258149)) (lf 3359023)) (node (node (lf 1171471) (lf 1008918473160097832) (lf 1171471) (lf 1171471)) (node (lf 56630687948871) (lf 74769609555976) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930667) (lf 8560280143281303289912) (lf 68727060930667) (lf 68727060930667)) (lf 3277149)) (node (node (lf 12416458901) (lf 927851479636181056) (lf 12416458901) (lf 12416458901)) (node (lf 51132458639373) (lf 7248052236) (lf 51132458639373) (lf 51132458639373)) (lf 8121147479) (lf 1116982327450206224)) (node (node (lf 1315106069256880132) (lf 119860592590926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9224371956933029675162) (lf 108861583835156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023615) (lf 79167521783824))) (node (node (node (lf 10000343173) (lf 1008919572671741980) (lf 10000343173) (lf 10000343173)) (node (lf 66524816023593) (lf 1099000917779185732) (lf 66524816023593) (lf 66524816023593)) (node (lf 7986798631) (lf 1044926380263669798) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 9346855575561) (lf 1008926169741606952) (lf 9346855575561) (lf 9346855575561)) (node (lf 1646665) (lf 882780298319052808) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 127556503011396) (lf 7449731119) (lf 7449731119)) (lf 3228009)) (node (node (lf 14698111115) (lf 14630469696) (lf 14698111115) (lf 14698111115)) (node (lf 113813078204559) (lf 101162317971468) (lf 113813078204559) (lf 113813078204559)) (lf 66528440295481) (lf 100066497396790)) (node (node (lf 31338833174565) (lf 136355548954736) (lf 31338833174565) (lf 31338833174565)) (node (lf 123160135155916) (lf 101158828195876) (lf 123160135155916) (lf 123160135155916)) (lf 17249018081) (lf 1116971880478474256))) (node (node (node (lf 11208417415) (lf 918829986595848232) (lf 11208417415) (lf 11208417415)) (node (lf 516143) (lf 14765514844) (lf 516143) (lf 516143)) (node (lf 66528037642313) (lf 884778) (lf 66528037642313) (lf 66528037642313)) (lf 3342663)) (node (node (lf 12013707411) (lf 123156980039726) (lf 12013707411) (lf 12013707411)) (node (lf 127556839325892) (lf 8560172030501967134728) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657395039200706664) (lf 13556711498) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539313)) (node (node (lf 1319063) (lf 9150503904843137646664) (lf 1319063) (lf 1319063)) (node (lf 981902380672499858) (lf 111057922768908) (lf 981902380672499858) (lf 981902380672499858)) (lf 1153058410315186360) (lf 136350381572160)) (node (node (lf 58827831894059) (lf 122608834625548) (lf 58827831894059) (lf 58827831894059)) (node (lf 106390194929471084095537184) (lf 909834881834975268) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244301) (lf 7896125277042280857616)))) (node (node (node (node (lf 155659) (lf 131948911853596) (lf 155659) (lf 155659)) (node (lf 11289920813158002606098) (lf 1004410480183771174) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 7248478244) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 5033271307) (lf 136347495432232) (lf 5033271307) (lf 5033271307)) (node (lf 11953940561512599404548) (lf 9126903816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117020816129425608) (lf 108863999754296) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211609)) (node (node (lf 1237139) (lf 9150512902146787754038) (lf 1237139) (lf 1237139)) (node (lf 8043708269824413548682) (lf 9932275724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727597867123) (lf 134155988795496) (lf 68727597867123) (lf 68727597867123)) (lf 3506559)) (node (node (lf 15100813457) (lf 117661435084876) (lf 15100813457) (lf 15100813457)) (node (lf 1549304248956297302) (lf 1044916484390027284) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 909407) (lf 16107462768))) (node (node (node (lf 7158066364012550996100) (lf 927851479636181020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104730989123407757334) (lf 12348547128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 828753596807315494) (lf 7852564549) (lf 7852564549)) (lf 3309875)) (node (node (lf 5301739535) (lf 13825065000) (lf 5301739535) (lf 5301739535)) (node (lf 98531217821732469624815622) (lf 9127100424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314408036) (lf 7453376426261984362564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440993)) (node (node (lf 87970997764232) (lf 1117002666804314176) (lf 87970997764232) (lf 87970997764232)) (node (lf 12249124504285601103884) (lf 882796790993436684) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16712130803) (lf 113260637044764)) (node (node (lf 30239321546759) (lf 9150666037728258162766) (lf 30239321546759) (lf 30239321546759)) (node (lf 53332555817037) (lf 120956211920916) (lf 53332555817037) (lf 53332555817037)) (lf 2105473) (lf 1008885487810871312))) (node (node (node (lf 1006706695) (lf 16107044892) (lf 1006706695) (lf 1006706695)) (node (lf 1405189058262908968) (lf 122608834773062) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15638257863) (lf 12348489770) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 1224996691971784716) (lf 136347764326440) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 57730333745223) (lf 7453286321284087955464) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194287) (lf 945863681135755332) (lf 16175194287) (lf 16175194287)) (lf 3195245)) (node (node (lf 51129237020685) (lf 1015872) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071978770998018190) (lf 13153894412) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528305946681) (lf 1116992774085738550)) (node (node (lf 57728185999399) (lf 9150593984532266614870) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832845004) (lf 134148203560996) (lf 14832845004) (lf 14832845004)) (lf 3219847) (lf 7379517363785671557136))) (node (node (node (lf 22541129293831) (lf 900819985864507432) (lf 22541129293831) (lf 22541129293831)) (node (lf 1441222253865320504) (lf 15570108511) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 108807751488355205487820872) (lf 107764085456946) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260747)) (node (node (lf 12013756563) (lf 9150593962542034059310) (lf 12013756563) (lf 12013756563)) (node (lf 127556839309448) (lf 111059801817096) (lf 127556839309448) (lf 127556839309448)) (node (lf 1990771) (lf 134153975529546) (lf 1990771) (lf 1990771)) (lf 3342709)) (node (node (lf 1269911) (lf 119860189937736) (lf 1269911) (lf 1269911)) (node (lf 1761367) (lf 14764703756) (lf 1761367) (lf 1761367)) (lf 8389615675) (lf 13422362659)) (node (node (lf 1433647) (lf 122605478903828) (lf 1433647) (lf 1433647)) (node (lf 123709958095008) (lf 107759387836452) (lf 123709958095008) (lf 123709958095008)) (lf 3457297) (lf 9150512881256066826256)))) (node (node (node (node (lf 1106053) (lf 900819985864507420) (lf 1106053) (lf 1106053)) (node (lf 1466517) (lf 1004418176765280294) (lf 1466517) (lf 1466517)) (node (lf 1892515) (lf 1099005860212703268) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 111061010333835) (lf 13422362664) (lf 111061010333835) (lf 111061010333835)) (node (lf 125907840311429) (lf 6567707497755597504520) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449976939) (lf 115461069619256) (lf 7449976939) (lf 7449976939)) (lf 3391835)) (node (node (lf 12282159251) (lf 113254932676666) (lf 12282159251) (lf 12282159251)) (node (lf 1679437) (lf 2818867212) (lf 1679437) (lf 1679437)) (lf 1675407239156768882) (lf 89619861667856)) (node (node (lf 352291) (lf 136353133035596) (lf 352291) (lf 352291)) (node (lf 51133398278219) (lf 747678909252026388) (lf 51133398278219) (lf 51133398278219)) (lf 2105583) (lf 1335420))) (node (node (node (lf 2483101701) (lf 1080973869248479260) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925158) (lf 1004411581708681284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477)) (lf 3211577)) (node (node (lf 9731956871) (lf 14630469672) (lf 9731956871) (lf 9731956871)) (node (lf 127008023060679) (lf 1098953083654012936) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314358860) (lf 111063828348996) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539297)) (node (node (lf 101165808386184) (lf 1080976068271767616) (lf 101165808386184) (lf 101165808386184)) (node (lf 13758972100) (lf 11945787404) (lf 13758972100) (lf 13758972100)) (lf 16577880279) (lf 109962102112296)) (node (node (lf 88859811120682653817520134) (lf 136353804124246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68725718605853) (lf 91262283989028) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521) (lf 819734300642836496))) (node (node (node (lf 2617434119) (lf 1008926169741606940) (lf 2617434119) (lf 2617434119)) (node (lf 2039993) (lf 14966931530) (lf 2039993) (lf 2039993)) (node (lf 16577781959) (lf 13153894442) (lf 16577781959) (lf 16577781959)) (lf 3227973)) (node (node (lf 87970662170760) (lf 1080959575597252654) (lf 87970662170760) (lf 87970662170760)) (node (lf 48933166948361) (lf 7231952413996934955016) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 1098986069003436100) (lf 16040911023) (lf 16040911023)) (lf 3342701)) (node (node (lf 270351) (lf 1080987063388209216) (lf 270351) (lf 270351)) (node (lf 50033618214931) (lf 107759387836428) (lf 50033618214931) (lf 50033618214931)) (lf 113643749955258445950943288) (lf 113260637044800)) (node (node (lf 57727112224777) (lf 1117015861212676192) (lf 57727112224777) (lf 57727112224777)) (node (lf 778327) (lf 97863783039012) (lf 778327) (lf 778327)) (lf 3293443) (lf 900799095143661584))) (node (node (node (lf 9740205138888510980100) (lf 963870381587218472) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 581699) (lf 884831) (lf 581699) (lf 581699)) (node (lf 108807751488355205487591464) (lf 115460666966066) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359055)) (node (node (lf 1220629) (lf 927841584031465526) (lf 1220629) (lf 1220629)) (node (lf 99740291179273090748661770) (lf 127552476479496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896947) (lf 14093582418) (lf 7986896947) (lf 7986896947)) (lf 3473785)) (node (node (lf 1826967) (lf 13422788680) (lf 1826967) (lf 1826967)) (node (lf 103367511432038389123694614) (lf 115455969345548) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16846250203) (lf 13691805772)) (node (node (lf 11142328850567594819598) (lf 14966489108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876645) (lf 108858899480612) (lf 876645) (lf 876645)) (lf 3195157) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 524316) (lf 1597573) (lf 1597573)) (node (lf 2007225) (lf 516138) (lf 2007225) (lf 2007225)) (node (lf 1876069) (lf 11140415526) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 42333143965709) (lf 109959484866600) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026930679425286276) (lf 8117233999950018412552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 12348915768) (lf 7181262891) (lf 7181262891)) (lf 3539291)) (node (node (lf 14429905047) (lf 15033172026) (lf 14429905047) (lf 14429905047)) (node (lf 59929625469003) (lf 111055640756236) (lf 59929625469003) (lf 59929625469003)) (lf 16712114419) (lf 10939924496)) (node (node (lf 1315073083908046852) (lf 9150548943038434689100) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 138003542139083) (lf 101165002326036) (lf 138003542139083) (lf 138003542139083)) (lf 2056431) (lf 1080987066810892384))) (node (node (node (lf 4630618117) (lf 963882476215304220) (lf 4630618117) (lf 4630618117)) (node (lf 1515577) (lf 13154115652) (lf 1515577) (lf 1515577)) (node (lf 7449944167) (lf 127554489745446) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 11745222791) (lf 1015848) (lf 11745222791) (lf 11745222791)) (node (lf 7896134315035445444742) (lf 747672310840082440) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 9002920942854914785348) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 6107144219) (lf 1080977167783411776) (lf 6107144219) (lf 6107144219)) (node (lf 1695823) (lf 12348489740) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 123151745310760)) (node (node (lf 1035927981531652258) (lf 14630748250) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 68725718491165) (lf 91265370996772) (lf 68725718491165) (lf 68725718491165)) (lf 8657969249) (lf 927820693310341136))) (node (node (node (lf 11208302727) (lf 1117024657037197340) (lf 11208302727) (lf 11208302727)) (node (lf 11585104751532957843482) (lf 14966997074) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1908841) (lf 14093533226) (lf 1908841) (lf 1908841)) (lf 3162439)) (node (node (lf 5570207763) (lf 8265060175009817395246) (lf 5570207763) (lf 5570207763)) (node (lf 128106595147973) (lf 8560117987306438590472) (lf 128106595147973) (lf 128106595147973)) (node (lf 70926084186217) (lf 127556637229126) (lf 70926084186217) (lf 70926084186217)) (lf 3441009)) (node (node (lf 188431) (lf 112163608428616) (lf 188431) (lf 188431)) (node (lf 12470512451469747699730) (lf 108858899480588) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 141303956185273) (lf 123156241842240)) (node (node (lf 10920940888539839889416) (lf 12818907144) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1827031) (lf 990893079265738788) (lf 1827031) (lf 1827031)) (lf 3211529) (lf 1116971880478670864))) (node (node (node (lf 9731907719) (lf 123151745237032) (lf 9731907719) (lf 9731907719)) (node (lf 1630403) (lf 122609640079442) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 11946262578) (lf 136904835915977) (lf 136904835915977)) (lf 3162451)) (node (node (lf 151734014066692) (lf 109963377180726) (lf 151734014066692) (lf 151734014066692)) (node (lf 129206509478091) (lf 990866690986934280) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662547) (lf 14764703832) (lf 16443662547) (lf 16443662547)) (lf 3375485)) (node (node (lf 2214830097) (lf 9150593976835685220424) (lf 2214830097) (lf 2214830097)) (node (lf 1108007568553951382) (lf 1099005860212703244) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329366109) (lf 1008919577168183374)) (node (node (lf 1433745) (lf 122606686879780) (lf 1433745) (lf 1433745)) (node (lf 942187) (lf 720932) (lf 942187) (lf 942187)) (lf 3375389) (lf 100059182333980))))) (node (node (node (node (node (lf 155653) (lf 327708) (lf 155653) (lf 155653)) (node (lf 32439284424723) (lf 1826852) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925349) (lf 115454627168292) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 900799099506311300) (lf 119852807749672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11953832472922519257092) (lf 74769206706184) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150666052579048063176) (lf 8560172056890246201400) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342675)) (node (node (lf 5838659603) (lf 8265060179407863906358) (lf 5838659603) (lf 5838659603)) (node (lf 129207314800843) (lf 81366276538380) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 14764834908) (lf 16846315699) (lf 16846315699)) (lf 3539325)) (node (node (lf 6510092321) (lf 7896134317226884448332) (lf 6510092321) (lf 6510092321)) (node (lf 66526426882121) (lf 909808493555646484) (lf 66526426882121) (lf 66526426882121)) (lf 1056863) (lf 15033172003))) (node (node (node (lf 1204363) (lf 136347495432220) (lf 1204363) (lf 1204363)) (node (lf 31339772796967) (lf 14966734898) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852630117) (lf 9002812839971183280166) (lf 7852630117) (lf 7852630117)) (lf 3506479)) (node (node (lf 1140973579) (lf 1080976068271767592) (lf 1140973579) (lf 1140973579)) (node (lf 47834057990151) (lf 801715503818375176) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792478797) (lf 990893080339775544) (lf 68726792478797) (lf 68726792478797)) (lf 3318163)) (node (node (lf 12416360585) (lf 13422362688) (lf 12416360585) (lf 12416360585)) (node (lf 59928551661581) (lf 134148203511820) (lf 59928551661581) (lf 59928551661581)) (lf 8121147447) (lf 100066497314844)) (node (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (node (lf 9224371956933029609626) (lf 111060607123476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958111) (lf 79169132396560))) (node (node (node (lf 13221568645) (lf 14362001436) (lf 13221568645) (lf 13221568645)) (node (lf 1405158271937331240) (lf 13288333382) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6912794663) (lf 1098969576329019430) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 18143082815497) (lf 1117015860944044072) (lf 18143082815497) (lf 18143082815497)) (node (lf 48933166964805) (lf 9127149576) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194347) (lf 13154222148) (lf 16175194347) (lf 16175194347)) (lf 3309929)) (node (node (lf 119857170497674) (lf 15033172032) (lf 119857170497674) (lf 119857170497674)) (node (lf 1071978770998051014) (lf 1098979471933243404) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 66528440164409) (lf 12215148598)) (node (node (lf 22542605918217) (lf 16107143280) (lf 22542605918217) (lf 22542605918217)) (node (lf 123160135155916) (lf 344100) (lf 123160135155916) (lf 123160135155916)) (lf 17248952545) (lf 79173159026704))) (node (node (node (lf 13355901063) (lf 11677319208) (lf 13355901063) (lf 13355901063)) (node (lf 1564855) (lf 14764728412) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 16375513130) (lf 66528037642281) (lf 66528037642281)) (lf 3457353)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (node (lf 110514207752328) (lf 882780301003620360) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194345) (lf 120959835799626) (lf 16175194345) (lf 16175194345)) (lf 3178869)) (node (node (lf 1319055) (lf 918844283468480584) (lf 1319055) (lf 1319055)) (node (lf 1089988771729391762) (lf 1098989367538040844) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1153058410180968632) (lf 136347495456832)) (node (node (lf 10994736881380318601250) (lf 1564684) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12987084341976450695200) (lf 13153894436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293453) (lf 8265060158517142978576)))) (node (node (node (node (lf 286739) (lf 136347495235612) (lf 286739) (lf 286739)) (node (lf 16308953267) (lf 1004411579695415334) (lf 16308953267) (lf 16308953267)) (node (lf 1925351) (lf 134148203937828) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 5033517067) (lf 8322023464) (lf 5033517067) (lf 5033517067)) (node (lf 125907840344261) (lf 74772696367112) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117024664621465800) (lf 891813887195267128) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3293529)) (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (node (lf 8634004080183119200394) (lf 81369766199308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867109) (lf 16375513196) (lf 68727597867109) (lf 68727597867109)) (lf 3539327)) (node (node (lf 1335331) (lf 119860458373196) (lf 1335331) (lf 1335331)) (node (lf 1549304248486510664) (lf 81371108507668) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 115457138689183988937637950) (lf 16107044931))) (node (node (node (lf 1089541) (lf 13422362652) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 12819300408) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564517) (lf 828753598149492774) (lf 7852564517) (lf 7852564517)) (lf 3326259)) (node (node (lf 3154239495) (lf 1008919572671741992) (lf 3154239495) (lf 3154239495)) (node (lf 118211393167559) (lf 74772696563720) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429734148749317144652) (lf 108864805060676) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3473761)) (node (node (lf 101165808402580) (lf 927853678659469376) (lf 101165808402580) (lf 101165808402580)) (node (lf 121509793849541) (lf 11140382732) (lf 121509793849541) (lf 121509793849541)) (lf 16712130791) (lf 1335324)) (node (node (lf 56628540153895) (lf 119861129461846) (lf 56628540153895) (lf 56628540153895)) (node (lf 68725987057755) (lf 127553281785876) (lf 68725987057755) (lf 68725987057755)) (lf 8658067577) (lf 1080943082922541072))) (node (node (node (lf 1543577607) (lf 16643981340) (lf 1543577607) (lf 1543577607)) (node (lf 1405189058732695592) (lf 1099000917913403462) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 15638257831) (lf 101160975794218) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 1224996691971784712) (lf 100067235512366) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 48933166964745) (lf 97865662087176) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 1044942872669519940) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 10477894764999764770828) (lf 1008923970718318656) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8781650092016033906830) (lf 945863679390810124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 70926621024345) (lf 100066497888310)) (node (node (lf 57727112241161) (lf 9150593986731289870426) (lf 57727112241161) (lf 57727112241161)) (node (lf 15034196172) (lf 11945787428) (lf 15034196172) (lf 15034196172)) (lf 3227907) (lf 7527091316375616405520))) (node (node (node (lf 22541129293829) (lf 918834384642424872) (lf 22541129293829) (lf 22541129293829)) (node (lf 11806492703664705568800) (lf 15571083368) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820840) (lf 882803390747803698) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293515)) (node (node (lf 14161240211) (lf 100059853570102) (lf 14161240211) (lf 14161240211)) (node (lf 1663051) (lf 115457848393736) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 945866979670638666) (lf 7986913395) (lf 7986913395)) (lf 3252619)) (node (node (lf 1269903) (lf 123158724870216) (lf 1269903) (lf 1269903)) (node (lf 48934106587207) (lf 15570108428) (lf 48934106587207) (lf 48934106587207)) (lf 8255332411) (lf 13423370312)) (node (node (lf 25841409253391) (lf 1004413777510744084) (lf 25841409253391) (lf 25841409253391)) (node (lf 1153045214564941984) (lf 1098986069003108388) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490065) (lf 117657408552976)))) (node (node (node (node (lf 1138821) (lf 109955995140124) (lf 1138821) (lf 1138821)) (node (lf 2007219) (lf 122606687289382) (lf 2007219) (lf 2007219)) (node (lf 1990891) (lf 134148204101668) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 15944059559947) (lf 963880277192015912) (lf 15944059559947) (lf 15944059559947)) (node (lf 1026932878649893058) (lf 6789068426640514777096) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8255283307) (lf 12348751928) (lf 8255283307) (lf 8255283307)) (lf 3440987)) (node (node (lf 14429642899) (lf 131948912050234) (lf 14429642899) (lf 14429642899)) (node (lf 51132458688581) (lf 97859890610188) (lf 51132458688581) (lf 51132458688581)) (lf 1675405039932162148) (lf 819744752043212816)) (node (node (lf 417827) (lf 13691224140) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961242) (lf 9002758786880050085908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105567) (lf 1008923975214694486))) (node (node (node (lf 4630585349) (lf 1117002666804314140) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 1004413780731969604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547845) (lf 115459861659686) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 13892722831) (lf 15033172008) (lf 13892722831) (lf 13892722831)) (node (lf 118210990497927) (lf 747672307753074696) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 7748542345840383574084) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 1269787) (lf 1117004865827602496) (lf 1269787) (lf 1269787)) (node (lf 14765629642) (lf 1044932977064558604) (lf 14765629642) (lf 14765629642)) (lf 16577880247) (lf 113260637044776)) (node (node (lf 100617059360903) (lf 14362312790) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725987057741) (lf 828753594659684388) (lf 68725987057741) (lf 68725987057741)) (lf 8658034801) (lf 79169132494864))) (node (node (node (lf 4765048839) (lf 1117012562409111580) (lf 4765048839) (lf 4765048839)) (node (lf 32439015923739) (lf 1004423676739420234) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 1044942872669356074) (lf 16577781927) (lf 16577781927)) (lf 3260741)) (node (node (lf 1204243) (lf 95665833639982) (lf 1204243) (lf 1204243)) (node (lf 57729259970569) (lf 101164197019656) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 909835983628353606) (lf 16040714415) (lf 16040714415)) (lf 3285391)) (node (node (lf 778273) (lf 1117015860944044096) (lf 778273) (lf 778273)) (node (lf 63228026183699) (lf 1098986069003108364) (lf 63228026183699) (lf 63228026183699)) (lf 113643749955258445145505848) (lf 524323)) (node (node (lf 57728185999369) (lf 1117024657305698416) (lf 57728185999369) (lf 57728185999369)) (node (lf 778319) (lf 882806686598234148) (lf 778319) (lf 778319)) (lf 3318163) (lf 918813493921579024))) (node (node (node (lf 9740205152082650513412) (lf 1008906378532012072) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 614467) (lf 1826924) (lf 614467) (lf 614467)) (node (lf 108807751488355205353373736) (lf 11946098738) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457359)) (node (node (lf 1243008891726479364) (lf 12214337590) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 99740291233316286277107722) (lf 9127690248) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 120960372670546) (lf 7718199347) (lf 7718199347)) (lf 3539321)) (node (node (lf 1564815) (lf 8265123239698251857992) (lf 1564815) (lf 1564815)) (node (lf 135804116164807) (lf 127550328864780) (lf 135804116164807) (lf 135804116164807)) (lf 138004951548122) (lf 1008918477656555596)) (node (node (lf 11745419407) (lf 1004418175557320724) (lf 11745419407) (lf 11745419407)) (node (lf 942181) (lf 13556596772) (lf 942181) (lf 942181)) (lf 3277077) (lf 963849493416689680)))) (node (node (node (node (lf 1138823) (lf 117653516058652) (lf 1138823) (lf 1138823)) (node (lf 16443187349) (lf 1564714) (lf 16443187349) (lf 16443187349)) (node (lf 7315726437) (lf 91265371029542) (lf 7315726437) (lf 7315726437)) (lf 3260715)) (node (node (lf 9887580933094851559428) (lf 927853678659469352) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1026932878448541828) (lf 666607518889443336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 134152767569976) (lf 16040943819) (lf 16040943819)) (lf 3178845)) (node (node (lf 10134659209) (lf 16107044922) (lf 10134659209) (lf 10134659209)) (node (lf 51132458688525) (lf 294924) (lf 51132458688525) (lf 51132458688525)) (lf 16712114405) (lf 963859940119330832)) (node (node (lf 1315106069458231330) (lf 8855446073854818779212) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 121510733373595) (lf 7305793440084505690132) (lf 121510733373595) (lf 121510733373595)) (lf 2056415) (lf 1117015863829921888))) (node (node (node (lf 2483200005) (lf 1008918473160097820) (lf 2483200005) (lf 2483200005)) (node (lf 35737953558569) (lf 14966882372) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986815079) (lf 11140956198) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 13892706439) (lf 1008923970718318632) (lf 13892706439) (lf 13892706439)) (node (lf 8486430125394151096454) (lf 8560036922513145774088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 115461874925636) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 3959644179) (lf 1117005965339246656) (lf 3959644179) (lf 3959644179)) (node (lf 12322848423038629232654) (lf 101160975794188) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 9150697582724241866934) (lf 131952334995496)) (node (node (lf 1035923583015338118) (lf 131956428636256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12839492374438441861196) (lf 91266713174052) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 8657969217) (lf 9664004112))) (node (node (node (lf 13355786375) (lf 136347764326428) (lf 13355786375) (lf 13355786375)) (node (lf 532543) (lf 1564760) (lf 532543) (lf 532543)) (node (lf 62129454243913) (lf 720938) (lf 62129454243913) (lf 62129454243913)) (lf 3211591)) (node (node (lf 5570453523) (lf 113261375242286) (lf 5570453523) (lf 5570453523)) (node (lf 110514274869385) (lf 828737105475076104) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662171752) (lf 13288439878) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457393)) (node (node (lf 778255) (lf 7896125307828606435400) (lf 778255) (lf 778255)) (node (lf 12470512453668770955282) (lf 13556596748) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153058410315284712) (lf 131948912050211)) (node (node (lf 10920940896786378440712) (lf 14966390792) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1827023) (lf 1044936275599491108) (lf 1827023) (lf 1827023)) (lf 3293449) (lf 79173159223312))) (node (node (node (lf 13490004103) (lf 109955995140136) (lf 13490004103) (lf 13490004103)) (node (lf 1663171) (lf 1099000918718709842) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 134152364916786) (lf 136905372803301) (lf 136905372803301)) (lf 3195219)) (node (node (lf 1243008891726479364) (lf 8265042165009354391606) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 113813212455051) (lf 1044909887320686600) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662515) (lf 15570108504) (lf 16443662515) (lf 16443662515)) (lf 3391869)) (node (node (lf 4362346525) (lf 1008916276016054344) (lf 4362346525) (lf 4362346525)) (node (lf 1108007568553853078) (lf 134148204101644) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14020102025499227619436) (lf 1080977171206242382)) (node (node (lf 1974447) (lf 122608834625572) (lf 1974447) (lf 1974447)) (node (lf 942147) (lf 14764703780) (lf 942147) (lf 942147)) (lf 3391773) (lf 4295295004))))) (node (node (node (node (node (lf 286725) (lf 117653515862044) (lf 286725) (lf 286725)) (node (lf 63225878470707) (lf 120959097602084) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990885) (lf 120952453791780) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 1138699) (lf 123151745286184) (lf 1138699) (lf 1138699)) (node (lf 97926681079912863791333380) (lf 828737101985054728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465828) (lf 882806689282687032) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424599)) (node (node (lf 3691175943) (lf 8855355989767643299894) (lf 3691175943) (lf 3691175943)) (node (lf 120410416439435) (lf 747678904554258444) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 134155183489116) (lf 16309182643) (lf 16309182643)) (lf 3359103)) (node (node (lf 1319057) (lf 8265069198701746569292) (lf 1319057) (lf 1319057)) (node (lf 66526963769417) (lf 9932406804) (lf 66526963769417) (lf 66526963769417)) (lf 1007727) (lf 15033720928))) (node (node (node (lf 1335435) (lf 8322023452) (lf 1335435) (lf 1335435)) (node (lf 65424767508519) (lf 1004418177570586674) (lf 65424767508519) (lf 65424767508519)) (node (lf 7315693637) (lf 7231952430489609371686) (lf 7315693637) (lf 7315693637)) (lf 3522863)) (node (node (lf 1140973575) (lf 1117004865827602472) (lf 1140973575) (lf 1140973575)) (node (lf 98531217821735768226848834) (lf 828737101985251336) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930661) (lf 1044936275868319800) (lf 68727060930661) (lf 68727060930661)) (lf 3375457)) (node (node (lf 12416458889) (lf 1008916274136809536) (lf 12416458889) (lf 12416458889)) (node (lf 59929625468941) (lf 801731996492808204) (lf 59929625468941) (lf 59929625468941)) (lf 7986798647) (lf 4295254044)) (node (node (lf 30239724216359) (lf 131955220676686) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224371956382669815962) (lf 115458653700116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079) (lf 927820693310242832))) (node (node (node (lf 13221666949) (lf 14630469660) (lf 13221666949) (lf 13221666949)) (node (lf 11511308769138242404392) (lf 14966898758) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16040927463) (lf 11945787434) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 10035172900632860393480) (lf 123153624596520) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 57729259987013) (lf 74772696612872) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 134153572876356) (lf 16175194343) (lf 16175194343)) (lf 3342697)) (node (node (lf 15944730714125) (lf 16107044928) (lf 15944730714125) (lf 15944730714125)) (node (lf 999912930287337614) (lf 891820483057057804) (lf 999912930287337614) (lf 999912930287337614)) (lf 66528306077785) (lf 1008906383028650038)) (node (node (lf 57727112241189) (lf 16644014200) (lf 57727112241189) (lf 57727112241189)) (node (lf 15034196186) (lf 5905924132) (lf 15034196186) (lf 15034196186)) (lf 3162371) (lf 95667175669776))) (node (node (node (lf 13356032135) (lf 100059450884136) (lf 13356032135) (lf 13356032135)) (node (lf 1564847) (lf 14967079004) (lf 1564847) (lf 1564847)) (node (lf 62129453998121) (lf 101167015591986) (lf 62129453998121) (lf 62129453998121)) (lf 3162443)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (node (lf 1044945627757707400) (lf 108860778528776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17248952553) (lf 127556905664586) (lf 17248952553) (lf 17248952553)) (lf 3277173)) (node (node (lf 1564833) (lf 9150512912042392404040) (lf 1564833) (lf 1564833)) (node (lf 1089990970752647314) (lf 14093533196) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056315) (lf 10939760704)) (node (node (lf 10994736874783047434250) (lf 778252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12987084341976450662432) (lf 107758045659172) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326221) (lf 9150503874056812068880)))) (node (node (node (node (lf 548883) (lf 8321826844) (lf 548883) (lf 548883)) (node (lf 1089971177395601554) (lf 12819152934) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990887) (lf 1044956066809085988) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 13624270987) (lf 918844280247222312) (lf 13624270987) (lf 13624270987)) (node (lf 112713432342661) (lf 1044909887320064008) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117024664621449416) (lf 111063023042616) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342681)) (node (node (lf 1499287) (lf 136351656640566) (lf 1499287) (lf 1499287)) (node (lf 8634058123378647646346) (lf 1044916484389896204) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936103172250681444) (lf 120953527566424) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 10939293760)) (node (node (lf 303139) (lf 123158993305676) (lf 303139) (lf 303139)) (node (lf 1549304248956297288) (lf 747678904822841364) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 2105595) (lf 16644333688))) (node (node (node (lf 872488965) (lf 981894675969933340) (lf 872488965) (lf 872488965)) (node (lf 135802102669479) (lf 14966784056) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 107763280150566) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 5301985295) (lf 113258019799080) (lf 5301985295) (lf 5301985295)) (node (lf 127007486189767) (lf 1044909887320260616) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408012) (lf 891820484265033796) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3490145)) (node (node (lf 101165137297544) (lf 13690830912) (lf 101165137297544) (lf 101165137297544)) (node (lf 120960038027460) (lf 1098969576328445964) (lf 120960038027460) (lf 120960038027460)) (lf 16712130775) (lf 123156241842204)) (node (node (lf 56628540137479) (lf 123159664394326) (lf 56628540137479) (lf 56628540137479)) (node (lf 53332555816989) (lf 9932996628) (lf 53332555816989) (lf 53332555816989)) (lf 8658067569) (lf 1116971880478375952))) (node (node (node (lf 2617319431) (lf 1015836) (lf 2617319431) (lf 2617319431)) (node (lf 1515703) (lf 13557555274) (lf 1515703) (lf 1515703)) (node (lf 16040911047) (lf 990893079265738794) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 1224996691971768328) (lf 11677417518) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 57729259986953) (lf 7748434226463977652232) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 990899677409542212) (lf 16040943791) (lf 16040943791)) (lf 3260781)) (node (node (lf 10478164982626875818004) (lf 1117010363385823296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1728595) (lf 990899676335603724) (lf 1728595) (lf 1728595)) (lf 66527500640313) (lf 1335354)) (node (node (lf 31338833158153) (lf 1117012562677792858) (lf 31338833158153) (lf 31338833158153)) (node (lf 794719) (lf 97862440861732) (lf 794719) (lf 794719)) (lf 3260675) (lf 9150404794865009737744))) (node (node (node (lf 40134926016521) (lf 927841584031383592) (lf 40134926016521) (lf 40134926016521)) (node (lf 1441222253865320480) (lf 884799) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 108807456308923179341512744) (lf 108863597101106) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342667)) (node (node (lf 14161436819) (lf 900819985864589366) (lf 14161436819) (lf 14161436819)) (node (lf 50033081294923) (lf 9127526408) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 990902975944425546) (lf 7852679251) (lf 7852679251)) (lf 3424633)) (node (node (lf 1237135) (lf 131954818023496) (lf 1237135) (lf 1237135)) (node (lf 48934106587159) (lf 884748) (lf 48934106587159) (lf 48934106587159)) (lf 8255135803) (lf 927853684363739212)) (node (node (lf 61026049810471) (lf 12819005460) (lf 61026049810471) (lf 61026049810471)) (node (lf 140752589668512) (lf 909835981346619428) (lf 140752589668512) (lf 140752589668512)) (lf 3522833) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 112155286831132) (lf 1204357) (lf 1204357)) (node (lf 16443138197) (lf 1098969576328912934) (lf 16443138197) (lf 16443138197)) (node (lf 1925283) (lf 828753594659717158) (lf 1925283) (lf 1925283)) (lf 3211559)) (node (node (lf 42333143932939) (lf 1008916274136809512) (lf 42333143932939) (lf 42333143932939)) (node (lf 918844288368394372) (lf 7231790284410349322248) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315742795) (lf 120958627840056) (lf 7315742795) (lf 7315742795)) (lf 3473755)) (node (node (lf 12282159239) (lf 918844280247222330) (lf 12282159239) (lf 12282159239)) (node (lf 59928551710789) (lf 101158828146700) (lf 59928551710789) (lf 59928551710789)) (lf 1675407238955417700) (lf 89619861864464)) (node (node (lf 1368227) (lf 8265105227498765598796) (lf 1368227) (lf 1368227)) (node (lf 104576584825608357357895706) (lf 9932455956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535) (lf 1117010366271782998))) (node (node (node (lf 1409392645) (lf 109959484866588) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 13153894463) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134155989721284) (lf 11140792358) (lf 134155989721284) (lf 134155989721284)) (lf 3309881)) (node (node (lf 11745222795) (lf 16107044904) (lf 11745222795) (lf 11745222795)) (node (lf 127008023109831) (lf 6789149491433807593480) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 8117477227315245695044) (lf 7584211051) (lf 7584211051)) (lf 3195235)) (node (node (lf 1946378251) (lf 112158508154944) (lf 1946378251) (lf 1946378251)) (node (lf 120960038027460) (lf 882806686598234124) (lf 120960038027460) (lf 120960038027460)) (lf 16577781975) (lf 1335336)) (node (node (lf 127005875364007) (lf 123159932829786) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332555702301) (lf 882796790993436708) (lf 53332555702301) (lf 53332555702301)) (lf 8658034785) (lf 900799095143464976))) (node (node (node (lf 9597689991) (lf 119855089664028) (lf 9597689991) (lf 9597689991)) (node (lf 67623924949035) (lf 1099000918181838922) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 107759387836458) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 1543675923) (lf 109962840309806) (lf 1543675923) (lf 1543675923)) (node (lf 57730333745161) (lf 828737104132898824) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 13288276038) (lf 1974385) (lf 1974385)) (lf 3375473)) (node (node (lf 221207) (lf 1117024657037197376) (lf 221207) (lf 221207)) (node (lf 12470512453668972421186) (lf 909835981346619404) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 136905775554793) (lf 1335360)) (node (node (lf 10920724715757726105608) (lf 1004393985495842824) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1843423) (lf 12348489764) (lf 1843423) (lf 1843423)) (lf 3326211) (lf 9664200720))) (node (node (node (lf 9740205152083120300038) (lf 109955995090984) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 680003) (lf 16375513183) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 120958225186866) (lf 136905372803303) (lf 136905372803303)) (lf 3490127)) (node (node (lf 1243008891726479364) (lf 1008906378532094006) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 99740291233317385788735498) (lf 134149546344456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 127557442535506) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 8855419050058031251528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 135804116164759) (lf 134148203937804) (lf 135804116164759) (lf 135804116164759)) (lf 68727732084845) (lf 1080976071694614604)) (node (node (lf 16040452263) (lf 1004423673115541524) (lf 16040452263) (lf 16040452263)) (node (lf 876647) (lf 111057922768932) (lf 876647) (lf 876647)) (lf 3293461) (lf 9150593946049359642640)))) (node (node (node (node (lf 1204359) (lf 119852807749660) (lf 1204359) (lf 1204359)) (node (lf 2007189) (lf 778282) (lf 2007189) (lf 2007189)) (node (lf 7852597349) (lf 1044926379994726438) (lf 7852597349) (lf 7852597349)) (lf 3309867)) (node (node (lf 9887797105876965343236) (lf 13690830888) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1630279) (lf 9002677715489687502856) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1044936275599753272) (lf 16846250187) (lf 16846250187)) (lf 3195229)) (node (node (lf 12416376969) (lf 16643981370) (lf 12416376969) (lf 12416376969)) (node (lf 59928551710733) (lf 5905874956) (lf 59928551710733) (lf 59928551710733)) (lf 136355885498596) (lf 1008895936393117712)) (node (node (lf 10773348921001831055364) (lf 9150593979034708475980) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410684874907) (lf 107762072190996) (lf 120410684874907) (lf 120410684874907)) (lf 2023663) (lf 1117024659922944112))) (node (node (node (lf 4630683653) (lf 13825064988) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023607) (lf 1004418178778546244) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274567) (lf 134151559610406) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 13892968591) (lf 1117010363385823272) (lf 13892968591) (lf 13892968591)) (node (lf 8486466154191170060422) (lf 747672312182259720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 13154058308) (lf 7449927759) (lf 7449927759)) (lf 3178857)) (node (node (lf 6107389979) (lf 113258019799104) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339945998) (lf 990893079265738764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2039929) (lf 11678277678)) (node (node (lf 1035927981061849222) (lf 136354475212896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12839366271999406604316) (lf 1098969576328445988) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8657838145) (lf 1008885487810969616))) (node (node (node (lf 11208351879) (lf 819750793317302312) (lf 11208351879) (lf 11208351879)) (node (lf 516155) (lf 778328) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 14764703786) (lf 66527500754985) (lf 66527500754985)) (lf 3227975)) (node (node (lf 10134659219) (lf 8265069182209072152622) (lf 10134659219) (lf 10134659219)) (node (lf 128106595147913) (lf 107761266884616) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657395039200723052) (lf 134153707094086) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3482023)) (node (node (lf 86441664369572614215221262) (lf 8265060189303468556360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410953375891) (lf 945866977925742604) (lf 120410953375891) (lf 120410953375891)) (lf 1153058410315284664) (lf 131952334995520)) (node (node (lf 10920940896786378424328) (lf 1099000913752653832) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1843297) (lf 101162317971492) (lf 1843297) (lf 1843297)) (lf 3326217) (lf 9150485859658302554128))) (node (node (node (lf 9731907717) (lf 112155286831144) (lf 9731907717) (lf 9731907717)) (node (lf 1728707) (lf 134155384815704) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 7453367412465659838520) (lf 132506789388489) (lf 132506789388489)) (lf 3227987)) (node (node (lf 151734483853316) (lf 9150485880549023481910) (lf 151734483853316) (lf 151734483853316)) (node (lf 129207314784459) (lf 74774039166984) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880275) (lf 884824) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 6509830173) (lf 9150666034429723279432) (lf 6509830173) (lf 6509830173)) (node (lf 9076798001593970114710) (lf 747678904554389524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025499227619420) (lf 1117005968225271886)) (node (node (lf 1974417) (lf 516132) (lf 1974417) (lf 1974417)) (node (lf 942115) (lf 15570108452) (lf 942115) (lf 942115)) (lf 3473693) (lf 109955994943516))))) (node (node (node (node (node (lf 155655) (lf 123151745089564) (lf 155655) (lf 155655)) (node (lf 63225878437907) (lf 134155384815652) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876163) (lf 127550328864804) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 2885787659) (lf 131948912050216) (lf 2885787659) (lf 2885787659)) (node (lf 11953940559313576148996) (lf 882780298318807048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110461640) (lf 9002893914660080746552) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178841)) (node (node (lf 5838921751) (lf 9150503894947532996662) (lf 5838921751) (lf 5838921751)) (node (lf 8634058124478226456770) (lf 882786895388639244) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007157) (lf 15570141288) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 1843361) (lf 9150512914241415659596) (lf 1843361) (lf 1843361)) (node (lf 1549291054346977352) (lf 81369766330388) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 974959) (lf 15033172035))) (node (node (node (lf 1335443) (lf 918844280247222300) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855638) (lf 891817741928415288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693605) (lf 101166210285606) (lf 7315693605) (lf 7315693605)) (lf 3162419)) (node (node (lf 3154255887) (lf 112158508154920) (lf 3154255887) (lf 3154255887)) (node (lf 98531217785703672605851654) (lf 882780298319003656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 1098979471933669432) (lf 68727060930637) (lf 68727060930637)) (lf 3408225)) (node (node (lf 828750302433935496) (lf 1080973869248479296) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12249124504285601153036) (lf 828753594659684364) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7986667575) (lf 10939269148)) (node (node (lf 56628003282983) (lf 8855446074954330406990) (lf 56628003282983) (lf 56628003282983)) (node (lf 1810525) (lf 9932832788) (lf 1810525) (lf 1810525)) (lf 9445859000902036996286) (lf 963849490866077712))) (node (node (node (lf 1105927) (lf 15033171996) (lf 1105927) (lf 1105927)) (node (lf 1405189058732695606) (lf 1004418178912763974) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16577798375) (lf 882806686598234154) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 1224988445433233416) (lf 131949717749800) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 40136939708425) (lf 1044909887320309768) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 8560235113882099269700) (lf 16175194319) (lf 16175194319)) (lf 3178861)) (node (node (lf 18143888187405) (lf 16643981376) (lf 18143888187405) (lf 18143888187405)) (node (lf 1071978770998050958) (lf 909834881834975244) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528306077753) (lf 1080963977066709046)) (node (node (lf 31338833174537) (lf 8855446079352376918102) (lf 31338833174537) (lf 31338833174537)) (node (lf 123160135155916) (lf 127550328487972) (lf 123160135155916) (lf 123160135155916)) (lf 3187075) (lf 819734301314039824))) (node (node (node (lf 1122313) (lf 100059853537320) (lf 1122313) (lf 1122313)) (node (lf 1441187619047669792) (lf 15570821224) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66527500509225) (lf 7305793456577180106802) (lf 66527500509225) (lf 66527500509225)) (lf 3244363)) (node (node (lf 14161207443) (lf 11677958190) (lf 14161207443) (lf 14161207443)) (node (lf 127556839325832) (lf 891787498916200456) (lf 127556839325832) (lf 127556839325832)) (node (lf 140753663541480) (lf 13556875338) (lf 140753663541480) (lf 140753663541480)) (lf 3309941)) (node (node (lf 1826977) (lf 117661166649416) (lf 1826977) (lf 1826977)) (node (lf 8929206034056095482002) (lf 720908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615707) (lf 918844286085726280)) (node (node (lf 10994736881380117200906) (lf 1826828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 140752589668572) (lf 1044942872669356068) (lf 140752589668572) (lf 140752589668572)) (lf 3375377) (lf 113259361976336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677319196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515699) (lf 14966636582) (lf 1515699) (lf 1515699)) (node (lf 1892547) (lf 127550597431332) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 13624369291) (lf 927851479636181032) (lf 13624369291) (lf 13624369291)) (node (lf 125907571875973) (lf 666607514057605128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 909828287046959160) (lf 1925227) (lf 1925227)) (lf 3359067)) (node (node (lf 1761431) (lf 9150593966940080570422) (lf 1761431) (lf 1761431)) (node (lf 8634058124478159274122) (lf 91262015537164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 1099005860212736104) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1335363)) (node (node (lf 319523) (lf 131955086458956) (lf 319523) (lf 319523)) (node (lf 1794139) (lf 91269397528596) (lf 1794139) (lf 1794139)) (lf 2105591) (lf 16643981379))) (node (node (node (lf 1409359877) (lf 1008916274136809500) (lf 1409359877) (lf 1409359877)) (node (lf 7010591510958326464662) (lf 1099000916973879352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 882796793678037030) (lf 16443580645) (lf 16443580645)) (lf 3178809)) (node (node (lf 9731956875) (lf 14362001448) (lf 9731956875) (lf 9731956875)) (node (lf 113812943986823) (lf 74774038741000) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788191944845590604) (lf 891820485607211076) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3514795)) (node (node (lf 101165808402568) (lf 1008918473160097856) (lf 101165808402568) (lf 101165808402568)) (node (lf 120960038027460) (lf 344076) (lf 120960038027460) (lf 120960038027460)) (lf 16712130743) (lf 10939269160)) (node (node (lf 88859811084653856798556166) (lf 131955757547606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133398229021) (lf 134150351650836) (lf 51133398229021) (lf 51133398229021)) (lf 8658067553) (lf 79173158928400))) (node (node (node (lf 4764803079) (lf 1008923970718318620) (lf 4764803079) (lf 4764803079)) (node (lf 16711622839) (lf 13556768842) (lf 16711622839) (lf 16711622839)) (node (lf 16040911015) (lf 1044936275599491114) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 9731956873) (lf 11677466670) (lf 9731956873) (lf 9731956873)) (node (lf 57730333745221) (lf 8117369107938839773192) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911055) (lf 1044942872938086468) (lf 16040911055) (lf 16040911055)) (lf 3309933)) (node (node (lf 10478164982626875817996) (lf 119855089664064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 63228026216531) (lf 1044942872669356044) (lf 63228026216531) (lf 63228026216531)) (lf 113643749955258445950943320) (lf 112161125400640)) (node (node (lf 57728185999397) (lf 9150666047623862812768) (lf 57728185999397) (lf 57728185999397)) (node (lf 778331) (lf 1044932977064558628) (lf 778331) (lf 778331)) (lf 3285391) (lf 79169132642320))) (node (node (node (lf 9740061023700435124228) (lf 12214255656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 565315) (lf 1564780) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 111062620389426) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 918834384642506806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99739700883462732043010058) (lf 120955406614536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 1098989367538319434) (lf 7852679219) (lf 7852679219)) (lf 3449251)) (node (node (lf 1564823) (lf 136352864600136) (lf 1564823) (lf 1564823)) (node (lf 103367511432038939215052822) (lf 16375513100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16846315739) (lf 13691543628)) (node (node (lf 11142328850567594852366) (lf 9932890132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 843877) (lf 13288128548) (lf 843877) (lf 843877)) (lf 3178773) (lf 131951059927056)))) (node (node (node (node (lf 1335429) (lf 113254932676636) (lf 1335429) (lf 1335429)) (node (lf 1515669) (lf 1099000915765919782) (lf 1515669) (lf 1515669)) (node (lf 8929278100447367282850) (lf 882796790993469478) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424553)) (node (node (lf 15944059559941) (lf 1117002666804314152) (lf 15944059559941) (lf 15944059559941)) (node (lf 8412634141899923931268) (lf 81372987424776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 127555697705016) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 14429642887) (lf 13690830906) (lf 14429642887) (lf 14429642887)) (node (lf 42336231399437) (lf 107756703219724) (lf 42336231399437) (lf 42336231399437)) (lf 1675407239156768868) (lf 918823943845543952)) (node (node (lf 1466531) (lf 8855401037858544992332) (lf 1466531) (lf 1466531)) (node (lf 121510733439179) (lf 97866467393556) (lf 121510733439179) (lf 121510733439179)) (lf 2056439) (lf 1117012562409111619))) (node (node (node (lf 2483134469) (lf 13690830876) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 13154902084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 120957419880486) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 13892706443) (lf 16643981352) (lf 13892706443) (lf 13892706443)) (node (lf 8486466157489772093634) (lf 91268592222216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211047) (lf 909834884116725828) (lf 7584211047) (lf 7584211047)) (lf 3260771)) (node (node (lf 3959660571) (lf 13825065024) (lf 3959660571) (lf 3959660571)) (node (lf 14765629636) (lf 909828284765110284) (lf 14765629636) (lf 14765629636)) (lf 16577781943) (lf 123156241842216)) (node (node (lf 819750800901554310) (lf 136354072559706) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 68725987057693) (lf 11140382756) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753) (lf 918813493921382416))) (node (node (node (lf 10134560903) (lf 1117015860944044060) (lf 10134560903) (lf 10134560903)) (node (lf 11585104751532957909018) (lf 14093639762) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266164902) (lf 13556596778) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661)) (node (node (lf 3422724115) (lf 112161863598126) (lf 3422724115) (lf 3422724115)) (node (lf 12101532535098123534344) (lf 8117396129536604045320) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129856946281) (lf 120959567364166) (lf 62129856946281) (lf 62129856946281)) (lf 3408241)) (node (node (lf 221199) (lf 131949717749824) (lf 221199) (lf 221199)) (node (lf 12470404365078690807826) (lf 13288128524) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 141303956283625) (lf 548928)) (node (node (lf 10920940896786378440740) (lf 1004411577682149384) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1827035) (lf 101160975794212) (lf 1827035) (lf 1827035)) (lf 3178761) (lf 1008885487811166224))) (node (node (node (lf 9740205152083120300036) (lf 112155286781992) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1614019) (lf 16376389748) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 127555295051826) (lf 132506789404873) (lf 132506789404873)) (lf 3539279)) (node (node (lf 151734483853330) (lf 100063880151094) (lf 151734483853330) (lf 151734483853330)) (node (lf 120410416455883) (lf 945830694444744712) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846332147) (lf 14093746258) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 1318945) (lf 8855446071655795523656) (lf 1318945) (lf 1318945)) (node (lf 999917328870719638) (lf 120953527566348) (lf 999917328870719638) (lf 999917328870719638)) (lf 70926889558125) (lf 13825761358)) (node (node (lf 1071961176664227982) (lf 122605479493652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942183) (lf 14093533220) (lf 942183) (lf 942183)) (lf 3326229) (lf 9150666003643397701648)))) (node (node (node (node (lf 1335431) (lf 123151745286172) (lf 1335431) (lf 1335431)) (node (lf 134152768077972) (lf 1826858) (lf 134152768077972) (lf 134152768077972)) (node (lf 7047258181) (lf 1098969576328478758) (lf 7047258181) (lf 7047258181)) (lf 3326251)) (node (node (lf 9887797112474035109892) (lf 963882476215304232) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 47834058006599) (lf 747672307484622856) (lf 47834058006599) (lf 47834058006599)) (node (lf 137454927306954) (lf 101162318233656) (lf 137454927306954) (lf 137454927306954)) (lf 3244381)) (node (node (lf 10805747849) (lf 918844280247222336) (lf 10805747849) (lf 10805747849)) (node (lf 59929625468997) (lf 127550328438796) (lf 59929625468997) (lf 59929625468997)) (lf 2023543) (lf 1080953530431176720)) (node (node (lf 10773348921001831055364) (lf 9150666036628746534988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9224371956933029675210) (lf 882786898073387028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023647) (lf 136350381604984))) (node (node (node (lf 4630814725) (lf 981897974504865820) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136297) (lf 122608700555332) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274535) (lf 1044926379995103270) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 1187857) (lf 117656066375720) (lf 1187857) (lf 1187857)) (node (lf 8486466157489704943750) (lf 828737101985300488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 120959433146436) (lf 7449927727) (lf 7449927727)) (lf 3211625)) (node (node (lf 14698111123) (lf 14362001472) (lf 14698111123) (lf 14698111123)) (node (lf 12322920488879339913230) (lf 1044936275599491084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 66528440295513) (lf 100066497347638)) (node (node (lf 8486322024707295297670) (lf 15033401440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709890977997) (lf 97859890659364) (lf 123709890977997) (lf 123709890977997)) (lf 17249018097) (lf 1080943082922639376))) (node (node (node (lf 13355835527) (lf 95661806960680) (lf 13355835527) (lf 13355835527)) (node (lf 516151) (lf 1826904) (lf 516151) (lf 516151)) (node (lf 62129454227497) (lf 15570108458) (lf 62129454227497) (lf 62129454227497)) (lf 3260743)) (node (node (lf 10403094675) (lf 117659421818926) (lf 10403094675) (lf 10403094675)) (node (lf 128106595131529) (lf 882780299661443080) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723048) (lf 1044943972181147718) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506545)) (node (node (lf 1319067) (lf 8855355999663247949896) (lf 1319067) (lf 1319067)) (node (lf 1089990970954113218) (lf 990902974870536204) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1121531563521933496) (lf 131948912074816)) (node (node (lf 32438747488267) (lf 122606686879756) (lf 32438747488267) (lf 32438747488267)) (node (lf 12987084341976450695256) (lf 1098979471933243428) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3178765) (lf 112159850332176))) (node (node (node (lf 13490004101) (lf 113254932676648) (lf 13490004101) (lf 13490004101)) (node (lf 1613893) (lf 1044956072647655516) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 107764488110136) (lf 136904835899593) (lf 136904835899593)) (lf 3277139)) (node (node (lf 1220755) (lf 7600977392753112088630) (lf 1220755) (lf 1220755)) (node (lf 120410282221707) (lf 1098953083654438920) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880243) (lf 16375513176) (lf 16577880243) (lf 16577880243)) (lf 3441021)) (node (node (lf 4362346513) (lf 1117002667073142856) (lf 4362346513) (lf 4362346513)) (node (lf 53332287348809) (lf 81366679322644) (lf 53332287348809) (lf 53332287348809)) (lf 14020102025499227553884) (lf 14362632278)) (node (node (lf 16107552912) (lf 1564708) (lf 16107552912) (lf 16107552912)) (node (lf 106994141370981130044981282) (lf 884772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077) (lf 112155286634524))))))
set_option maxRecDepth 524288 in
private def p21161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffa301c6b907fd0576301815c8c0318140ae45d58c020572007c5d5001d17462e8800e8b9b173400745cb8b96003a2e2c5c5001d37d6022865884af097412b425984ba09621c9c3cf07250dc61e8837086df0f441b7433b87a60cea19fc3d3067d0bbe13982ee85e709cc179435b84ea0d6a1f0c3cd07c10f7e1e683de853309dc14c43ed87aa0fb26e1c1951b8536d61ec8db49b8b09f46e24d8988aa36226f9c1811b4137c62de8d109b6312646d84d8f8a0a363a6a0c26f1a81068621381a09acb09746b24d6384e2358a0fbc26503ed0a5e13b8296873f0f5c1cf429384ee0a4a187c27b061d0c2613d8308860f09ec183434587b60d121a1c3db06850d261ed83488463098c118423584c608d211bc263046d0d7e13e835e837b06540de41b9832a06e20dfc195037d0d9e13e836686c309f41b041b7832a06da15ec27905790df61ec837c86f70f641bd437987b20de2117c263045d08ce1318232841b065c10642bf84f20afa15dc27905750ade13c82b6857309e415c430b84f60c2a186c27b06190d9613e836486ef0f641bb43a587ae0e921d0c3d707410e8e1eb83a287d30f541f443e787aa0f9a1f5c3d507d5377e13c8dde9bbb093c6ee4dc184fa370269dc3d91a7535361318d4c9bdf011468e42e59a2e06f422582e49bdb00f41434da59b4a0a1a6e6c0d91b99185e37786169bd7043c6e481288c5b1bbc3164de98a26379e14386550dcd379606b8dcc9bc717d43734de1830e04ba6efc06508aa0afa05cc0b9016a00a2143c26f050d3776131852f021a08ca1b1c27d06c5372e0878dca9bb705ec6ecc1370299375e0a080af02e90f961e683e48533010c14c4dd588961222261c4c50986105a6e9c263021a08ba6e8c6a90ddb1bbc3764dcf889612125b1c31506462d8a6e6c26f007a03e46d2828686c714141b14dcb87b214d4158837a9b930f6468b8dc30a6a0dea6e3c18702550d8e076836282270d941af811306f5187e24b808707fe079435d863d0c3d0a6e195829a9b8b038c1b24dc380b206f26e0c3d707b20d7a6dfc453089e169a104c193041136f613e80e306c536ee13e836299bf10f4027846f00e61b0c2edc6a30bb532b6086823496ef065422581b88dab029c12f84bb0b7235c426f86218daa18825b0c0a703e1134626884cd082d2d7e1b5838a969b064404381e687db170c1f64b47968e332c1668cac968f0b4c1638cde86272d1c1898b4d062a2dda189cb4716be0c4c5a84b5f86322d1e5b08b5f063e2d1a2efcd2b0bbd36e62cb858d0ac136de2d6857c9b6b043c1bc4ccd86360c5c6664db3807236ba6d8c1910116079a6d7c4250511195635186549b5b057c0b4812e9b57036401d8d3d1b5334d407c45f58d4617d26d3c4e509c6169a6d2c6570bef18f42fb4573881610342b94d1788aa345a6d1c5b104d536861e685b907c5367e21384970322021c0d081e51b3b34ac3034d9b89de035c07c82090c4e17ba6ccc27907b60f6415f4d9783ee023405e830a9b2b022c0f246278dea189a6c9c1851b2302cc0684bb59b2207340e38bb49b2330940e18bd2826304c466184291a1504c62118425198904b609681610261363e0768366844f097c1134d1184b634426c6c0330509362e13c805f017a0afa6c4c22b1a2d268665e832316cd0d761ae89a09b0f18fc6c2c7070c41360e0b2817301a1360635385fb8dfa17ea6bfc10f025d35f626f8d7b8daa19c20ddc1950375345e0ca8d169aeb35e46618d75196135e66bc8317062a2db26bccce706462d6a6bbc1c317fd35d618e8315169135ce25d84de9ae312ec0d281f0868f0f6c05e83469adf2b745798323151135b66b68cc306422db26b6c31f064a2d226b5cb691a060c8c65f4d69879a060c68883e31acf191c356c6af0d5935962b6813d04ad067e210819e9ac7110c02982a89ac318242ecc6f70bb1357e02780728ac70e3c1e4455f8ac6163c2af4d5d8d96182a6adc1d1033935662bc8325095d355e2e3864c9aab0ffc36386f50d65354e2bc8514833706340cd41a1831a00dc0d04d51892a12aa6a7c4970955352632886cb8dd61b2a30ccd490c31353629c81190465352e0c681a08ccb19946a4c6f50c99351e0a4809e9a8b006c00980829a87047c08d81749a8310a401e82889a7f036407d4d3d8856068269dc53902320de269cc27509da03641ad4d3781f634d630685f38da617ca699c6650dea177a258c5550aae169a256c3d507d90fc625883f10959001600280031a65037606f80dd02e90d1e269834686970f6c269834a852b09dc14a4d3389de0822698c3db068d348669086189a5f162c26f87050dab1c1c36a4d2d8dea199232cc2770535171e2e386589a3b09dc68e4d2b8dea186233fc10f02e9173e2e7867e8d7f10f415345c98b921afa694c46f07ee143232dc5c90cb5349e13b82989a4b174c30e4d23895e1994690c6f50d8d347e2d684de8c2b1bdc30a4d1d88660a6a335c031005a2c6a2e9c5d30cd5184e37a86129a371aac2f4c6dd0bd1044608a81110051042e08581090051346605380ca9a2f01940de4c8f87ae0bdc1a3426d84b609b263ecd17191e0c8c63e4d17863a0c5c6424ae7858a0b4c1678ae6833b06340ce428384de0a0a68acd131a2a00b40188b029a2b344c54780371501344e017803500762a0a688c18304d5) (ReplayFast.packedGroup 6 0x378c2894ef19cd6027a777c087013d3bb624b8b4c8bc317843054d3581f234d40cf4eeb809e0aa2774c43305313b9e01d8ee581f234d40ce4ee388920af2770c4f301b60d6276fc5131dbb1aec3064edb841218a476cc5f501f13b4616f8ed09daf03e42f9860d1a953b5628986e91da718446a54ed188620a62767c4f91b893b3613182651d9701640db4ec984ba15a435b4ec78b7638ee0bf8e3a89ff140c27f457f8ad215fa762c03b03313b0e0c3810f07d6163c1bd4e67815a399a760c10f02513afe04683309d2f06040548e9707c93af60398ebb9ac206726d9c5af1b6502c62e0855c815f02bc05880289d7301f403c80289d6f38441354eb5826e15a412b4eb38b5e0eac1f14eb1831212b2757c1811ce13ab60c083e4820f149c08382289d570edc45c4ea9885a0a1a753c3b1137d36066c083e09d4b148c1144ca7994e32942a48d0e994f15142a68ca6919311844644ced88c6380265ac3130df632d41918cec90ab03ac073817487530ecc1da83a910a93a8e720810d042204aa750c8a710ee39643ff4e9f87660ed44264e9189a602f41a44581816e1602707c1071d21096612c86398c7219020f7cd8703dd12360c18e0e8917122c200848c9cb712ec05385f90bfa36142f486db1cb5397e04c8e5e9d3b02a472fc1791cbe3a6e68d80c89d3305f472f4e97867a19ce33986aa9d2b04641bd4e93821e0dea6d9c3e11b6615f26e4c5af1b913a4629382269d1f0bfc0a083a29d170bdc7454e8d827e05d22f3c5e701953a2e2c68591074605ac6984e89821e35aa743c16b0745174e19f833d087a174c179413b8276095a742c5e50cad3a0e2e8861c9d0317243274e7f8082015c014463d80860a521b6c63d0272159c0ae836d072539f6086812a9cf72bc455481c5156d39e634886a69cef09b473ac14f1ce717fc3234e7181520322737ce49050d36f627c8dbc9cdb11940368df69cd717943684e698a62169a733c4c1067913fe27f85a69ccb13040f74e6388de172430446ad8c8e1ab41f245d38ba6180a730c137029d14960bc85251cbf0edc2d783e29cbb1aac36d85e90d4a361405384bb1cb735cc37a81cb0195396609b856904b119fe1ec867e9caf16c4136857f1cab1b4c32046638cc61aaa729c1831b45381670284dc9ca317243644e4f85d60cf2726c1571c75392e0ce8e498c22195a723cd1b07c93916056833e9c8705ec1db8da28a4b15a409b825d076e16bc0be83cd0d4a1a9c31b85fb0da6096412b814d029e15fc2be8d59010e125c27780d7013212ac3638d2b0c4e1acc0f282090a4a12fc35b4e41821a08ca706c4b91c1938fe054833f059a137a71ec0a71c7709b470880c89c73058c0b681289c6f112c71ac059037537266e483e29c67112c0dd4e318b6209b2717c5c31b5538b625c833c9c5701b40654e2988aa0af2713c18707d1389609c83b10ace0e52711c1d115e5388605484b90196074426f4d938102364a70fc427034238766ae84ae8b030bec04844e185ee0d1a26dc4e10b02136a70dc17d07c538660bd8e178b7609b270ac0a904da384e0658e118bd6191a707c5bd04d936066c0814e9b4716f46d14e0d81520cf2705c6db09bd38260a78d8107c5381e32486e09c0b37f41f24e0380ae020a700c4b909bd37fe1f18dfd8d5a1b7a2f3c6710bcd37ee26081f09bf3112c6e14df7819617b426f4deb8b9e194a6ebc16d025d37262bf8db38da61a9a6d7cdf31a36032a6d5c1870959368e13686470d5a0f8a6cdc33706620bdc1e2405780aa015c0ba4d978ba2180a2f6c5ed0dc1365626383489b1b10a46f443ff8d760ffa6b6c1a5176535ae155837a9ad302a40654d598afa108c2bf461f8322187a089c27d022534a620e8d2885cb06541724d53832a37aa656c2631959337e1668cde9a7b064c6cd4d1984f6365a666c1951b912d8601780f88e17108c6a9470988463562383c25b1ad11c166b68d6a8dfb0f5c6eb46fb863a333237bc3231b650a6e13d829a8deb09845b046ef84b6368a375c18d1b551b961378dae8dbb09bc6c646bf89323652357c2710d7d1a8e01d8d3c833f06340cf4199831a06620f7c26103dd078e0c881e283cf06440f341e58322079217ac27305e91a5e0bf8d1887c70f341f142a584e20a92154c271055108a612f82288363063c0d841af831e06ba0f8c26103e10bc613982f084d7096c135426984b609a2133c25b04cd0a1613782848c9700f4141428184de0a02144c26f05110d6613a8358854f09c4153435584ea0d521abc27506ad0e561e78394867b0f4c19e46018c961802324c64b0c91189632586248bdb192c2f6415d8d5e05722ffc6af0bfd19d635786748c7b1abc34b45eb8d5e17aa007c63d001d184631e86108bcb18f42f245dd8c7a1772315c63d0c55174635185d08d171a8c34545e38d46178a340c6a30d011b6e36e86da8ce71b7433946638dba198a342c6ef0d091b4e37e86fa8d231bf4348466f8dfa19ba31cc6fd0c711ade38386b68bab1c1c2ea468f8e0e1a3a338c7070ce118de38386368d771b4c37246a18da61a82319c6d30c651a7e375869e8ccf1bac33345e18dd61782344c6f70d1118c637b86308d671bd435945c58dea171233cc6f50cf1162e385858a8d731c242c546b78e0a162a1ffc6b707fd1ad635a83fe8d671acc1ff46058d76)) (q (ReplayFast.packedGroup 6 0xf5c25789f7876227d61db89b493e707a44dbc0bf03fd22c61888497010e00dc21083a7065628ec458864d0cae194469585e50c221b2c77681e51e560674255813702f2136472d814c866b26dc19a49e98842356a4dbc3d507ae0f12458c285059e297a2cdc43f087a27e46ef89fa86cf0b3c6f443538b8a0d4c359433593e20cd45328a5106ce343c2c9859f07ae156c2cd8a5886cf299419a836714a2343c1ea83d907ae22c44f48a7c916329ac2a288b114f1158e05481811c8e032a1c8c3d907b610fc21e8a091bbe28c21b3ca65066a29ac2c9859f0ab60d9c5198a41147e15142b183911a1e28f22b1c3d7136d0d9e2cf83350b26156c5328a6b06ce158c2a28a5e93bb0f641ed8a131bbe29221b3ca6b14fa0b3c01c841f1e86295432b85dd0b3e164c2ad85630a9a28bc4f98367081a27d4503812313ba07446af49f587b20f6c7b28a4a93e729f41ea83d907ae27a653d8391136a0e044d546e987b20f6c50b8ddf1495158e2b18a551a1e0f5c53d859b872226da1b3c3d907ae0d9a2b1c039083e0f541eb8f430ca61aec4db89bd0756145a19ac6e913d2299419a8d8f0b360cbc2b18a58866b294c519832107aa0f5c19a89eb931626341d5899291630e441eb83d9135629ac1ed8a5f06d629146ef8f6f141e276c0e588b093d30ccc6f746e99b1e27d44f589f313ee1254374866d0c2206844f44e858b9211a2176ceef1d0a1b92152c5c70cf20d641ab83f705da0a92153c05308860a9a6e8cdd10aa53dbe1ec83db00b60b6c15c4f6b862e0a227a9cf6b0cad21361ea83d7109a26e41d689be9e8f0cac1eb83db06120c1c00984030cb127861ec83d713c13d0e19082889ccb02b47324f3b82fa39dc1f14d11875626aa327c6890c9d07be2de8d11015a13040f74f0781b213b46cb4ee58b7612e40bf8edb9c1609aa740c5b91be639de6fe84de9cab16ec1344e0b9c161912726ce550af938a675d807686cf038c1b34d0f87b20f5c6874d8f89f23702687c0e306c1278613e8d8e93bf27846ef89de97e3016c15c4bed877202640bc85ad1c9a39da588c84d108b0eac4224a9d884a3d1a54dc0651c512a662df856095273a042364a9190aa36ea540c41d1e0d06be02981ae8ed3112c7ba46e981120c6c7a1468188920aea2f8c59d09cd158e1a683a7073e0e4418d898a89471434148c4a708d10a3e0c686a2812b010c022843305220a3c218809488b7022418e809c86b7001c03940958056004c0088d0f012a128c5848bad080610642008b85175e07440ce860b0d96181c0c6827509da0d6c5d18495063a1acc255845b12b10d6e27681d1033a181c33c85c7061a0c2c1c7833906b60d540038369057a3dbc5d042f18112125417844a388322a6c5478a9d150213b40d086070c1a19e435d85150a2615e42a38a991526083c548845d8ac63d4a04ac02b002600447b880950dd62aa204ac0d9083210043748b111dca13b406c84030832100413a8bcb032611742fa86811a7e3cec166804f12b202542e8445d8dce2fb427682750a2a144c79a85ef0cf217c422e84670ed2128c4ac4bed89da03645e88bed03962eec0de82211db52c4620c8b1117e2072c0e98f791eee08ac5ea4f79880206f47bbc20f17653cee1ac8369057a2fba5f8c40108322c4406c840317db3db42f8c4ed01b20d641ad8369071e0af418680f90be217645f68f3b17e12fb65f682cd17dd2fb64ac8d5f063a2fb2588c0d91dc91ba606c8b111dca3dcc3744f75845606f2374c4ed0dd2144c2a3820f16293dce06c8f6a962313b406c82751ee6072c0e88b0f16262c840de81930442082458886270c56125c371860508ba144a7b9c4ed01b222441668f7306b20da415e8b569ee71a0c308819f16353dc657a8419180203640158ee583a23b92178c31d05e13dbe16686ae9a1f2eac7b78d0f18222de406c802b1b513dbe3758bfc9edb1a0c7b5c5f701f136a66d481a086ef043c1bb4f6985863d9e19182849ecb0adc15f805b05d13d8e01b8031150d3d86216803f0339185630a86089ebf0e5c6e24f5d885a00fc6a54f5b8c4e181a7acc18f035206ac6cb4f5782f639da7aac0d71b513d4e06d84f306b53d4606b80f29e9f088c12446f38c921bca7a6c5b704d53d2e18f86e49e93100c209851c9e8f0a246a484aa9e8b07f42434709892e1c227a1c39105e53d064f68eee9e7f066c79ecd5d09553cee1668d5e9e2b0b9c6934ecd887a11b2506ca0d1e2a3b342d2859504ca360c79cc4e703fd3cde27c8dba9e6b036407c446b8b9211aa799c0db0b89243611d890c9e630e5c1af4f2f8076073475e44a389461aca796ce6f03393c96792819c9e57021c04e4f298b9211b2725ce4b05093c960198f249e4f00c40ce8f25859a013c30785db00e53c8e24b86b29e2b3c545064f2180220a5a78fc49905e127b6530814913d9378e06b8f1b1bc62d8278dc41d1e35398e2108e63033d3c76215819c9a6b035c69a4f1b89de3c1a78cc5d10c1d3c5e22a8065037d3c56131826516ed3b4e1448ed30cad39ce739814c9e2710c46fa4f118112183c2f1809e9e1f10f41524f0d80b60af2785c08b09320bca784c089013d3c1e2a285129e0b13e428e4f03807603e2780c43105253bfe076850504193bf616f8043052d3bee36584a89df3066477bc5e101393bd61cb83c89de7) (q (ReplayFast.packedGroup 6 0x30a464e81cb15a9267e2338465133d2ec65e381cb03a22ec25e3cbc7038630727d0cfa1039607445db4fa197fa070c61c4f9f883610946654785821604ba3bfc78d0f0a0e043bf4d8d807a36327bfc5051efd3be60438ef8952b00ec54a4f9d884e06727cdc5b91ced382e2dd8e0b1c313e661d6898a9f2f04dc7ab4f9590aa0d827c9c46109bd178621085e09f2316ec1354e4b885a392a7c7c5bb09b90f7e1ef8dfd9bfa136a702c5b91c09359e0c185bd07ca359c2464f8d9c0e385a068c16102da03427c5c27904ee0b8a704c56702720ec41c94cb7830e16442564cb582d205b4048810a84af055412b46fb83023822190c38115cd0c4e1898cb50df60c941908cb69c1302641da8e089f13014c0d84f87894e15fa7c2cc970a8a326a7c1cc931f0333fc2a38cfa903b0eac40e40c5818a0f8a677c5b50a420e046774f7f81da0d927bec0f1043d3dee1628ecc96172e1c01b8b0a8cc7329459f832319050b5e33182d69ef3113415f4dc9894e37224a8c5b50b6e2542573c5b715cd0b1e5768cbd058e33527bbc3ad12d13dc65768cbd05a633ea7b5c44d056d253e41283ad129d3da62138b4092fb16dc2dd897c86df24fc4a3838312450cfe24d830a853f148414f833f06dd22f6461837f117937a66d18de89ecb11642a94f638cea191a7a7c445090d0aee00f82ba841709341054115846608c408a81ba9e8f06540cb82309e873b242b486f90af9376e32385ff1bb5281e2678a069e7f065c13e8505082d082e1058e40827b15b409e83929e5b05f43d14f2399f632f41628cd49e2b325c64482c518fd3bf62da83e48233046411b4efb841a087a1cfc3a3073e04fc6dd4b478b720f921efc5b907bd0cfe0ac833e95bf2d1c56f4ebb95522f8c1698bfc80df3aec0374e29887a398a5a0c0311c512cde63e8b41166a0c5459b4ed38aea1ada753c0d71e313a8e08c82349c9700fc7254e959df6182a062cd1b018906be22181ae9d1b19d419f46ef82f61bba348c6910c81178601b8f2b0bc20672745c03b03390e961d283c49b5336a46834bf580c206f2590cbe916420c5c5fa4e5b97f22f8c1688aa8932f267c1c089969c8f01940dd4ae784d61bcc2a94adf95f62b9c56f4e3f94822c6a71ecd1705c538c61618bee9bd304741bd4dcd83063732331c66307c937460178aa69b9b16f43568df09b5332642a38d0a99df37441f2468185ba016c3404be18dda1b6258ccb1917c20c7458b4b1986460c5458c4cd197c60c8c58d4b7b99a233bc18b8b7a9b47016c15d4a9395260a1207dc5090d65027e07d8009013d367606b89aa9b33109c79f4d87806e36a2548cd8f1521044e6e08112941f05fc5074a11883e28426b8c0391ed134d601d8d349ab709347514d3782fe38f268cc2651a3127c621689f09a1f00dc0ce4b1180723daa53ec3ad1d4d29ee0c08da294f309846b84a49885a292252ac03f1ec5294e0bd8e309497061c6bf46f784de1bda35fc1910d7d292601f8284948f10f421f8c309483021c24b81e4947f10a41688286947b0e5c1864a338a723a52518c445088e169a517c1c11e9d28862188efc8ce70f8c339833e943f113415d4a1780be05d2509c0a90675283e1338d870de9282e5618a8915e6367c554469f81ae275a33ec69f0cf923a647480a70fe9282625c80a90c8e19142f586750db638fc0654a078996105a1f5c3bf05ee3a2c1f5815f02c60e8c2cc8d308e0f16f438349fb815212e419f44fb89f614724f8c03f1da51bf60c286fd1d720f5c74649e989723a024d6c2510255053e0be814e935713bc10445a394be363c52c845906ce26ac1b5859307aa0f642cf89ad0b4626bc2dc88af08c626c42b082390e0e24fa4d5c36713d20dac1ec884306d60f541ec89ab075a26b24f4cd8f14b126ae1ec83d706d626aa4efc36b1dc1277645783811165275e01d8d370339275658888468d4706343518d9d0d7d1ba6011830e8c5300c44f4459b82ce05c4094436786ce29121c8cd371a950d9e1ed83d91bbe283a10dc43d087e277421e843f04361ba4314839106ce166a314c43d087e086c37485450b3e11642c9855b13be18a44f8859b024622dc0e889d48c5310f421f89df086e03c40b88167025209347b789fa86cf15141f783f706cd086e21e843f0436363c503421b843618a42cd843f087a275416a843307de10dc22c803103a2067430785f50bb601cc4eb80071e0627c40228f148c53277c21e843f07ee10dc7b78a0b1b8601647ba82211442166c06d82090c5217d4781812313e1168e2d1859309cd086e1c882cf13be0fbc6e6821b13e1277e21e843f08b228244ef4a11807e0b3c7964367807e0d9a504c17102ce03c40954a0787b20f6c5088ddf148d27ee6e18a0a93af0f641ed82b71b320b04023807293ab0f641ed89d71bbe27524efc33507b20f6c4ef49f98c26175a4f9c03f1e59166e1ec83db0b35276e0268ebc9163064420d8f22866b0cd450143c7894211a219aca7313e2287c19a88b114d6168c2c984e7078e0c941918a651e8e28ea1e3c03707aa0f5c4ed860f0bc63bbc1e389f293b700dc210819d13d2073c4ed8123145922c61888a1f006e22c477785e30c1e0682458c335143e29ac458831114d6168c2c984e713e7125c0438037084229944fc86c70d9e34ac2f181e513e63caa4fcc49707aa) (ReplayFast.packedGroup 6 0x19c078831d064a2f2c63a8c6f147a31c43758c7b043204b2564c41b006a18a40e8860f168217d42ed809900e6001c07a429186220c741928ac915960b041888a2100860b6c5e58c7718e631b468e8427087a31ec0d085450c1a182435d85c90522145a567c4f9159b0e5c1b24ac9852618f414a8403159e2b240098095147a2b327eec52f1fb93f1e29083831f8d06b6313818f09de035c35985c5035a26aa818c03d1ea53f6620983649c9f191c33a84b90152393c1994e6987b239a20ddc4ff041903360f981ba818f031c0a880cc9f0f16cc32186450dda1b6c7ec85529cf302a476345e78152179c4fd439587c639e41ca42599c3204dc12c4dfd8b5a3e1a6f9cdfd1be540be1208df0a05b14bc2b04e778b7239dc7ed5029a0522dba815c46303b53fb606d8fec9eb7036c7ad8feca05333141918d0aa04f33041918d06a04b16742278234933f267c45284611145408e1918bfea04333f4670831d16cd407e205840309094076208840909090bb601c82eca03728cc5a38e46a03314bc11948f78862112416c84888d73057432386b9203223dc70b84a8a03316c42d58244a02f109c79e8ed8a02b10fc2365013849a32b2257c497095d404641b8993076e2632807ce6b1ddd40360c880870b893d567688a6a9b670edc0be8db29b03087410c812a8e0705f46c043e78426353215bc449056d050621983e907ce057c2e08f05074216341f3413f828204fa2bdc7030af53b16762803b1ea9402e32c8d748e071c0c324826c9ff30b847fc82e6a0131b1c6a7500788660a4a802c2d9052535ae2c8858f1ad50d0e1558e890b3a0d0a09fc13f00513a1e128812c8b33131c7a74571855a133c1a4434586860d142cc8e868adf15bc2b88416a00702cc1a45001808a349a7ffc4470a62105a7fec57907e13fee35083bc9ff3010c32c4ff78b7e139a7fac04305b6399a742c5451d090bbe1e983cf05dd0d561e783d109da0d5233ec3cf07a213b41dd867d06a90eee1e783cd07751b961e783d109da3fd437243bb8af20eea7facdeb06a93fce1e883cd070e3fbc7f8c6790d0d3c3e1e983d11e1d0bbe04482ee9fdf0f3c1e880d906ad3fb627982089fd712541794fe98c2218a27f3c2630a5e169a7f2c53506f53f8e205840309113b562158ed48a03140427e85a686fb14c42d3850106f913de22581bc89eb13dc27a85a69c5712042734dfb82fe38aa056c0ad1bf53f862958529082d137625c84dc9d6f05fc75b4fdf84a2122a7eec24f195935ae1558d6b02da0d2275bceb701953f6e2dc8eac94f30aac748462188c616cc0538d730c4229e27ecc58709bd01de296837a80eb01dc000807485db0c8c1764fd78b820f9a7eac4311a4d399673288909fa711442d3429f87060a7a7e8c19503ed3f3e6838d9f18bd0ae602f82b89f2705fc1364a0982fe16ec504826c8db316cc7c9429f897216cc23084df0db21b7c342829e9f9b3adc064429f8cea0a7a7e5c4f906bd120e20684829f9312ec35b4fc788c2154a15dc41105750156041805500b60d22733c05b0105399645b846111690c1e022829484af127418342278c8618fc316863704ae089a356c5b7030637c41c286ac8c47399473386750c45168e2d18a6a81fb061c07bc5c10959000e07e800301ed3f1622482dd090d3c6678c81989e7716e479d4faf8b7216bc4ab4f9b98fe0b3c64b4d71884a35c2722c42d1f5d25462d98950898313047224a3f806628fa76cc4271a1d3a8e2e08eb0841714cc1054e478a723a8a5a3c4551c8d0d4e13a835286db0f3c1b64adb81b23b62477cadb120e23bc49949078476090448348ef847e23ba47eccad112d23b67cd8b46912f225c47e823f048223b245dc8bb112123f647e823b125125d6231846712ee25d41d688309f873f0c0e781c917713f0e60381c1187d3f0664b8c27038a2f527dfcc9916720c8c63f4fbd9a920a027ddcc3903822ff2222c4450862121a4b3c96b12de0e044b34fb983b63ede30b86429f6b07145b54fb19f6232ac1648cc0943f016c50f4fb397f230d40e28cfa9f630b0c1678cd89f4f2d9c67083171979113e02c844e9bff0ebc1da89b4873b023c1ce81429bcf2cb459181c516f1364601e803f1709243e214803d1bce145a437c23d10dd06260c48d9091eb23d411d8241121d35de2dc8dff09b9225e43d8897047a21a26b0cd611f212eee43d870711292b6e452887d047a21aa55ecabd17ba2eec5574abd95b62eec0e08abc95b72b6c0e18c2a977707340e38bba958b367c5624c41987635dc5794b0190fa1c1c4504ab5956a310460781c316012ad655a8aaf038a2af255ac1d115693c7e6b08e1691eb254c11f88f491872214439823d118539be0c1817d0ff539262338465138135867038f8e8117022c78f4ad99ac2066255dcf5d085a00fc7374ab59776072c6074aa59eba3924524461b8d76186a54fcfa7156a2ab454f81c915492ad655a81cf03822aea55acab515b13ebe212841f181d113e22781ba956b071455a4fad887e07147314ab3958e07145594fab8d7613b428a4fa995aa2f5c0e18c28917b090448f48bb917a0e0c1c288ba9f4b30747d24fa79f4e074c0e38c389f4f325c0e58c26983b3e9c60e8aa89f4f071c0e68bb69f4b309c5ea81c315a53e8e64b8c2703962b4a73dcfa11cf530760e08ab6978f)))) (q (q (ReplayFast.packedGroup 6 0x8dc390851f0b1e16741c08f6509cd1dfe01281e903fe06540cb8119047205fc13386430dda1e6c0868fdd046e147c2c7859d09ce1dfc22c85bd0aa61e320e5c4c703951e6e11c817f032a065c08c810d1fba08dc3cd851f0b1e167427384590efe2b9a559c1c51a0d1e660fe8195032e1de408c877b04723f7480e87950f26020473d47938f26259a3cacd670f321e6c72a84631f0d1e4e3c9838506fe1e523c9c79b07061e4a548c3b71d011dee20a8779804a06943a1477597622acc55047738b6215fa3b6c5b31f8d1d9e0548dfa8ea310c4802474f8b7a3eba05cc01903d2009405c473d806e3be239dc4f915211cde60c81c3158502ce0598d308e6707a40ff472f882a1d0238fc727076e1d6238bc1fd0812104438b47198dc21d2a38bcea309091c460e38bb88dc3093420ac197032a374a141c10f00ed0096012873d050607e43884283850600943974283882a0604012873d16ba16f43708e53091a0a0c39946e183f61cea141c6450db6191c33a85eb074e12e473c8a090506393c6b489fb09be0c94033829d08b20b9c3b34415804a2dc439b40258e7a07ec012431b96563ed458d41cb8b7e38aa012cb710e7a2d7438c81cb004a1de43cc8cb90e3a1d643a8872c804b07e420a8b5d004a0c2c5ae86e10e3e1dec3ae80a91ca616f471d87170636339a370c74f0e2a1b8425387648dc306545ff8c3b03821b823a7c1951ca6123432286db0e2e2ffc61d81c509b51c5e18c832516b5072e38c8b710e7a2d740ca87730eda1dd425c85b903f21c5c0c0874f1f26191c32285eb0db635a471081cb09bd1dde3bb81951f821e260ca8fba8eef065422c8fc10392073c5db472981523ada38cc78919721c643aa873d16ba16ec7c987770e5232bc1d38e4e8eef1cf45ae87770ea316ec7c986450db6191c2f5817f032a12e46b48e211c16072e0e58bb68dc306040e181c509b61b7c37085eb0c9235a46f88750997307e439e4cb39c0e3952657cb711ca61cb25bdc17f1f212dc66d5873d16e217042d481fb16ba1e243bb874d0e6a1e443a1878d07a612e4231825f0a4615a46974b71832e06542c78591046e05b40fb4b6382fe0a0a5aec0bd09a63f42010c02114812d662b48e568d6b0ec435a44cd899a07da5aac5b71d6d0cfe269833e92f712e4327497392f620bc1d889728a732a6c29c8cac899313248124b53838a34d25a5c59d0b22156a22bc52b08ad1e0602180828ee316c47268268858f0b1c3c0877105862b925a2c3b70e0d1f5e57782cb19ad1e0656e877185960b4465543b582fa05ec0bc87d6818b05f41da80990189193e2dd8eda8c6318c430443e18b5e0f82279c4b91f1d0d665bd8b6319720c745a942778c6e3ad4100821e803309dc00c42a185420d446cb4315826e03c40a6428389723c7a13ec1690255036e5af836b01b613cc7f8835884f70e34327828284f316c475b42778f0240f43b8827704f209f45aa831504f60c745a28b4a96ab09e413e8b5d19a60c5c5b8836b16b12d161b58b4484f709dc13c827b04fa32ca18ac323062a2d525aec27704f209f4664836b195d2d5613c827b04fa2d541b58b5c8f0340e43c04cd384f209ec13e8ceb06d6334a659ccb306d632a21fbc03707ed1dae7398f9286db096c1b6864714a51ad62b385b10af918e631c8eb4881f14bc11844079f561b32010cd2b2011006635a827704f23c8c35a82c10ed60084203840f00323d1281fc25f04b6090a7a2cf4501051ad681f827b17f23d7430786550d6a292281fc27719793e2e01884271e7a06723b5c27704f20b1c3b54f8983a2072c5dc476b9f161daa36ec4250956352436e458d8b2e16342ae4e9b88863e22064c18101910f8e0c08e9b07c540f613b827b066137de2d980a90972118c6fb4e058972381281dc0991cc140e613c827d06ed0d2e05e834a9aef093c73e4b21894e35da58ccb1916410b5e0c082d6a06b22444598385116d26b608789aca067146c2af4f29846a14e622885391e193bf62638a1e9b4b0e5c1e24d298b3a16442b04c778c120fd47944c6f980e151c6054c1b8b9240525efd02716d52b2660f854518350276044809c9527107c21f8a9293e72f6c2a28bde8d6b1ad467047b18f6608f43d84873910a08f443946b5862e2d9a341c42d13e5025614a80950525197e087865b8a5a0de22eec1811df914360868bf48947369400141198a7204621fec3971efd0f1e02681c700e5002e191800b18d10a4623d8fe084af14041b240f58732095a005c29100162e5c188830680170ff4148831d064a0c441608c75172e31bc6fa8def1e2610642028c7b18ee3d7c6388c7306d610f4138854509da03d400580070552197c2e3865b0d761af435a83c70a190ff6188829109460ff420d82c1172e31b46f782db18f62b2c6398bcb03a2151476c860d0c121aec2e48473094e34a2251c307172d0ff663b82d918d90fde2768ed481eb13b421e842306d615141ac867b0cf2172437184a280e3036413a8035009e0b2c1b5868307fa0fdc15486610bee177400780f5012601c2341c0d9006a013c1b58359206a1a0a148c3112066005432c8431052a0b041488bcb159231da819d033179631c481bc0d91b0d40d62fb85dd01ea02640385033a06e40cc18e9034a06f0c9463a5035959a31ba819c311080a196400984130522) (q (ReplayFast.packedGroup 6 0x14cc0c54a1789a204fc1d1449d893a0ea250ac717043d049e0b1816d0f0a049a503c125023a05d2070c0e1005103be0b5816d01dd02461808090940712e470547c98f921f7411e87d0874304fc1d049f7806a17d42f1809e93cf10ac74549e19aba3ff204ec0370139276e2d085950ab9252e24a9016811b023c04684a8921b2e9c6788b6719fa40dc5fc4855995a3f74223848888e706340c78bb6803f007400f801b08ea11ca426c4e31e9d211624e830e8f3f06942d8823b0f3b3ee4135477f847606943bf479b89a20e8a203c4230af2101c7fe42ff827e0bfc048479597f6052458d47939656070459c4791876e0eac416478d9f623c8a3c4c263021a05d23c2c0ff020202e23bfc1db1f6e37c23bed00300a91de631e830702511dde0c3810f02551da605c81f68e43018402e81748e3f013c0e982cd005d1c762168de48b4f15a46d9459f815212e473645938a5a1582241c4830a3915be213819a82cf059c2b7429182ce0a4212bc16704ad06ee0b381ba8ab7059c7ca437d82ce0df2280c1670a0113d60b384f489ff059c70144b182ce3f9a254c1671a850ffe0b38a3087b7059c6d343d982ce13fa1ebc16710a907860b381e080af059c02b43d582ce36fa1e0c167096103760b380dc8753059c2d3417582ce05d21b3c4a90ab9086e1d4871c82cf297c1e0816714d60d9c10d82cf1406086c0e2868282cf059c1ed868114890f0610d82c304362aec50143358482252a10dca3b0e4229941e0832b066a29dc5398a5114be108c24a83d5043629621eaca3b02ce3dbc522836b1eaa0cd453b859307b2167c22c85450ab626c210dc1671ede291413889e10e3e288c52f8ed1032629ac10d83ff15010f063908a6507aa0f5c1e04661834200dc77b45a3881a1014243459b86fe26c219aca3b1b1e296452f81671ede29140b38ed1008610cc69389e7066a00d42d182c10e6a3dcc33041678b3608e40b347658c121d862e48ecc8b3728b410b859a8ebb00c40e189da82e310a46f2416782e2059c09747598a8a36323aace3303f6373a3a6c3231c951b167f486c48e970b44341474980b21da23a3c031009a070c039474581ae1c9a3a1c2231fd9192e01e8f530c951d0622482be8e7f112c24344a3807a128a39ac36b1ac51cbe01b8ed48e571184232880a8e4f40c46a0472384822432390c84d07aa0f5c3908845108d1c861ea83d713ed1c7e27484ed09de3704512471d9f3220da38dc5db005d133e1d98706899716742c884cf09961c6638b855c87cf08641f347178a3614640c54715968e28ca389c52107062b9a387c52d0ab91c362dc84de8dfb05e41dc903a8c07005c39a45bd821604a22b7c063142d147e2dc8e1a872b02ec014417d849a39f209cc13902fa0e52285c1811b5d0006000800701f111ce23d84d1028511c60c68f18889b0ecc59043ef88e60fbc238402f805e01ca148c44d1fa5006600c829089a300642b744c380323ffa09fc019027d12a600c8fe0891b00643c24417803232d220ac019140d098600c86fc846f006475c40af803202ba113c01909a1078600c8e7e83bf0064261411180320442085c019021500a600c80288317006420b41059ad636aa056c03b1dad005e00b8219015a005c11c848d032e065411b8217020a2ef46118b2d1886285460f8b930076068406b8427092e181c307860b1a5617d43658eed01e6081412a814903161d843b8879e831700940c5852303be1c343b286b30b5612fc7a141df804a09842db82690ee218fc7e484a8820b02b400b823704721234012818b032a10543aa878d0f221d34387872b0b6e09a4291850b0a1215a4321863f044e18b46c2863701ae08a472c8159020a077c0f081f1097e180c2fa85d11e0600d45874415802e08dc10b8239091a06545c88b7d160a2e340d086070c1634ac3658eed0e121d543c6872b081f16dc190cddb04d108de1288016815b02b400b824f0e8506262778ed4815b0c843a48025091a005c11c8761082a18fc6c280ad0efa06540cb8119021a08dc2c785bd03fa103c28f81890f2916f62de87208a3f3ac46c98792882b3954133879d02fe07f439043218e86105401281e903fe06540cb810d046e163c2ce84e7032a065c00b810d046e147c01281e903fe046411c84591c5e16f438a871b0e3a060c19045bd802e00940f481ff1c5e1dfc3aa4415832a065c08c81fd203a043411b858f1cf6103e0fe901d032a020475887931f65005e00b848d032a103c5d984150b7a090439745bd8dc21d22207c48d002e103c2de8415847e08ec3b0440f882a005c3a4848d032a1d041208b270e2630aa00bc197032a103c00b87410e321c8c07e8e430e891c4e21380370342183c305874b0e461d0439f85e30d96294c31f86371cb21c4c05f81fd1e56129c3a34713804a07a438981ff013213546a74017891a0654613801704761c543b287770e4e00940fe875d0976116438b871f1e761d6200bc48d032a2edc05f8779032a30740e7879b091a007c00b80830f12065416f82dd185a30d461d8c310f3235c23cdc48d032a2caa3ccc6570ef718440d04779891a16f60ca8c26891b00940f4848d0b7a38bc0ff45bd891a1de40ca8197021a08dc2c78eb0891b1d543bc877b047200940f4879903fe1dfc38e848d0b7a190c3768195032e046438d810d1fba) (ReplayFast.packedGroup 6 0x31fc4798c9886fb0c04240847d09c6180c19882d919262bfc5354301825a11f40fd84d516760c046fa82c105c60c7c5a38a3a861f043c657837706fa0bf46e243019bae1394271847d167639f419b82d91b2a0594096860301fe0c0427184e501fe29dc188821d09aa32646488c9b080e3252180ccaf06ee0bf4180830e9cfb07ec23e8b3b066639f46254b3b825a07ec59d8f1318952cee59d81fb0656312e1718b471f49305623b848108fa138c2728603020203fc4b28bb514892cee271847708fa13940fd860316760f6424f8bb588ee11f430184d107892cee23b81fb03723e9257fcb211d252be667e8b67064a33e257bcafd15ee2be42038afe957b0c9459c4a81884e353a3a0ce950339018e540823502da018c3a04a3b957a28ec4798bb4957f320456a8c9f16761b74625496588260c044b28ea894772f0460a81c3157d18c618e8c8c8497092c318819c86eb0dd451d4edb9a523fda76bc3851acd3b3e2198f049d73043c5198fe50379365e459837f115d05be2df8ddd0a5e08542ae416582ca05bc0974d7f8c0616fc096810f1afe14b432d870f02ca13e46cb8ece9d57125c80b47419a621d026ebc1631bad3aa60c5853b09351ec63d887c0967f11240b34a85967e2a1273ecdf50259024607f820b005202440c54b3f967e074458a42919bbe0a4426640bb869202ec7194c3f9892367c59c4bc789622dda1d2c3a506652bee3888fa895732f1c57d8c3f157133ae2698cea95f707240e38afa987f074c0e38c3e9a87350c5c6cb8d039e39f2675c0bd03ed095e27184e50c06095c1b98cea9d3f288c1184b43822a2dda28bc41f084a3292106c42f09090396072820c8a2301147ea43f38a2e0fcc2884a3194622d0a73fcc9715a607445ea4e7d839a2bea739c2011a99349e5fc81cd15d91c46693871097eb345c5fa8076822f406c0db8b470372045c7f24e6b8892121a388c71115552cbe5ad86bf165d21162f58d6887330cdc1988399108939a64948463124d395e1678bfc95672acc61d4e4f806e3eb2726cd01186e07145fd4dff9bfe211a718cc3d038a3422715cbf3063a2ffa430c861179538862058dc30999386e5c78bab038a2e1209cc5670271186e78d861b148134460fb84d31ef126ce68889b281d3167454040e581ca03a2566c5a10b2a1582444c5c12059221e4448886933f28f42098acc92bf267c4af4e0797c6408c58d449d839e392a24dc49b09390c3e7ec830e9c070cac68e4e01872e0d82621cbd513e231fa52cc4b114b1255601b8188901300fc404488988ce22244aa48879112221a583c5851cad14de29b8e348b4f226443a88950b4e1ff2201c40b0806121a42cc0391885202601b803b160d1cae395885908ce20226fdccbd154a2fe26edc4150691257e446896108c6257a444c46508c222226e0c991113a118c4c74d25961600d458e4ccb9576332a35fc6bf1a4a3c2a6d3c2cb1abd04e61d681388dbb0c8c36e4d6b8b7635aa664c03f1d51140e2818cc89b270e5c1958403061a008c202836487ab068c1ea476b82f21daa1b6c3b106d91b7624b86dc99db16cc6764d6b88ca380260fcda71b26211a0dacd4d036a3cfa5dcc9a119f923ce24b8d6a83bf180c0ef47238e4623cc11f8946926b307c198481597722fe2119c935076e2052088c2331e8e04425bacb75032a08ba6dfc64d050d0c7e64c8c7f063e3252437c8b710de2202074c0e902e9289e51b82c3144d1c6622d8e6b1aa1006623a85bf00321c626d9c381131936be07f812a995f043c74985a1195d364e1dc89be96e3364c6da41df83be2dc26d3c3dd1d3e40422cdc3dd12ce0e142cd4da5876625226cbc4d103be0ea2522ca450751364e2cb8a448613023c1844d8f8b6e09a2590c597164135c608080ff00510f5e1eb83649ad710947de84aa8da318ac3684bb5976a2b426aecb471e51350e5eb8c9d03a22b526a0c4010cb134d674a8d4a9a4f07340e08ab88e2b068c0dc83d5941a0f5208cc715023133ae26883da942f226444a83b70ff90ac615882b3142d334e7558802999303a41064cb9876e20aa56bcad7194207445ec495b925a359c4c6483592b620d44b04cb5859e299a657c37d1fca062a621c03d160525ce60b81c518a52576436823d10fd20d61c0895c80df00c4037480b90161fe411e87fa8f2325cc3c88f77106930ae2ca85a509cd17c62c785f098471004206851c983f0c3c1cd8336980f2fbc5fc82cb15512ef6188865892cb0acc014410b911e09044b240dd821600a406e812a977338c45f148bd92c222f444643d984c6062c51183d9022921862778c0083df21f4450889b03de21825d9cafd039a30225d8caf3039a2ffa5c9c87b1ace22525c8c8a11ace21f25c6cc0703a62aaa4b1c95d12c6209c1db895d1ca6247a29dc4470a752df64c6870712592dd6511823296e705b40b1812a96e3127c0c54b2d8b66154a593c59d0b221572590c49f09852c3e67e8af305a2330a573cad305a231fa540c597150120761db881c9503127c5114a778a0236ea17dc2fb1a6129ce5b9854716e9059e0b382bc94d7277445b4a658e4206da52fc24d1c8129661ea81bc94a3345c1f38dde948b39a429a818a818b055c062429184ca0a446c54a3b87ae36ea518cb3b0a8a2cfa516c3cb1b4a0cc2512c9bd138a0edc4254a238a6e))) (q (ReplayFast.packedGroup 6 0x8963c8822512ea21bc4a7872a8bc334047268bfb16d2178462e4a05941a28140e28a7e95ab12ec70549cf9176271c2318ad4938f25dc4e38383139d2b56232897895a3135c76947bf8f6e1efc25387c2929f0ec41db88c0903b20744a74abf98262f440b88b8a957331540438b50948b0c441e549cd8466250a137c26f04e232a2062c0c50df516f603d85bc8fc71f8c1c087e091eb058c0b687850255230e0e48bfc90af39fc42b8af1039e2aa242bc1d3039a2ff2077c1f701de1da2156c2ad1bb50d6e2ed835a8b2729147c041978b82164a070c19701c10a8613a82a090a7167459041b5836a391a2efc8f5118511de23b8aee855f134c15782fa844b089442b885b0756214a157c2af139514ce0438eef0bbe07921d6ca8903a22daa112c225076e0eb44e64115881a14cc08a4a7780fe01ec014480b8b1e202a1fbcbfb1a0a2da41fb8cf294d73e0c7c28a458a9215346844a3b83023cb2511cabb19062cd47278c248f8f090411f87c69427362c6ef81f69413377c17349eb82e61694698478180b21e024f0c9e1006a00ec58d49e1970a00dc58449d188561d72398c0170e61272e05b834885f700a405b82fa939330042a28bfc92db25b4231896e8987130c74949b38f0a38e24cbc9971335089611289d0875f25644b483af105503de0b180f6934300cc01e8a8e932b26446d98988846736941194967917222cc4408e431005259623084db17c22cb24a9c099101925367b88395059e0b5456e439599820b4457840b7816e0e5248acedd07e523f61c0889e91e70e3c35f48e983862b02464c26f04ea32ea463c8a914121eea437c8c9118d0d2e1a581fe90bb334c459421b843637fc4f54379821e0de42c7885c90cf307c808485d8b2e1674522439d83023972075c0eb0739209e72b8be2902300e458d480b8b2e16742d08a448feb28dc65a8a5a8e2b3a4468b8cea8e233a4454d8cea869733ac68b834a8c43235c3ef89011322263c310889c8d8b37e468b82e08af72a0c0e98b1e8aa71fd404c885686030c042554477839a074c60644198e4621ba1e1c3c3112d103e3fd80990f65101e408823d10650f862a4854d16f10f664ce838313290f0e5118cac874b209c2078914824f049c0fb437d8b6215ea19ac49702ed0c3e24b8a9c8603352414242258762272a031c30f044a018c0fd8b47074a0c0456f8b8d11210c061d28063044a07ec19a830f034628346d68dd706fa0c021d2c22503f62d1c03183a5193a2b5464f8c81191600cc7cf8d431e4a2f5a1d2c063044a07ec5a38f15066a045c18781a3141a36b46eb896706fb061c3c48a6486db320c56881d117a50cd62df8d291b7212c438a431f83f62d1a15bc23d10b908960318edb1c5e018c11282b7061e018c2f88f7111f90c3e03182e8856f07ec1748300844b018c26a8225153e0ba481a42259572327456a8c9f1852320421f8f9f05a611b43628bd680c738bc0314177884e3cf46a5416f8e4640d20b2cd971121018e30184e300c604b46eb816502ee11ec23a8d7f02de144458782c7056e34c44d0801900be0c0c1e189eb19f105be0318891025a05940bb816f08ea07ec0dc8afa82ef05dc0b2812d00c607ec288830f161e0b1c5a38c351cb61c4422484890832297426a819b0c0e183430586130c661b2c81f89a11b320fd41128221203606c402382bc844b230c4058e6f1b320fc424884930b5e0edc1f086a50d621adc324822514a6219a187cd271121095e492824112f105de649816582ca375c0968dad00c6138c0fd81fd0c06095c180847b08ea35fc288830f058e0adc59f8d3102ee006402f830307861c143ef88d71326262c4c48837125a029c1b6430f80c604b412b81fb060211d40b781b9183a2242180d0350e46406c2cd836f048226f212bc12d00c6144412b847503f604b40b781b900c62b9c7d2889084af04b4031851100c607ec573903512ce045c7d241ef884e27840ce405f857a0adc02f82f91a61018e0fd847d025a07bc0318df505c62d1c24083cb0e0a23bc1088dd280c7018c240812d02ca11f427184e50c06095c16c830f060229ac4598d6711010c060fe860309ca138c23e812d02ca018c12b82d9061e375c1958311090207bc6d6847703f6135407f8a7706022ecc10e837c8603180c1d2878907b205dc17e831f06020cd442b895311d2272c1b689d0874b06e460e425780c612040b2812d058207ec1718257074a29ac1888dfa874b07ec625425788ee120423e84e309ca180c80d810101fe259412b8b7080c704b423e83a51bea11f424081ef074a101c27181fb0c060b8c5a38d7500c623ba203c12d03f6406c477810120150e96199847d066204b430184e305b22bfc0b28dad176a138c27280ff14ee0e921becaf7039a3014601840718150c7e18f89b30702289219ac24112850c7e18f83811ca6251a18fc31f1ca6253218fc241127d0c0619a89c883df04b4240847d08b20c040f7837d1bea0bac0fe82e3053a23cc18f88a1114a21f43db85b71be2190c32386ed0cea284c44d82ab113e14841c0855291e70e9c7df8b0086fb07bc1808165025a120423e84e309ca180c1be82d919260c3c535437d866e07bc19582e3060205940968481058207ec26a8abf14d6406c60a41ef8602375c096847d0582138c0fd8d3106fa37d426a8b3703de) (q (ReplayFast.packedGroup 6 0xa8e2cd8b6a82db09d42ca4161883e3dea066c16102d9017602e80cc817f14d405f426f84e609ba0c1c18300f228ea048c10101210a8615182a086031094180416d82da0dd21a1c3431d120be4405847d0be118660ab86fa8bc3032c2f6870c84370e9c199821a8b4f36e4694849e8b4b0c7438c45a180b2020a2cdc31d19c9165e59c814917310ae654d8ceb05722bda2cac1931e6515ce6ef82308ad7373c80f8e9e8abb16fc2ae420784ca14da09dc56b040e04ea29bc07903fd140620d8cde890701fc243446b9aa20224778441d91d2305a208c0371e55102624b8d551a9d0f5627781931eb2181431589aa86cb32643188b3881cb06f420680e486bf01e41b2835f1b8a033c76040b38b2e163c1ea80b2880b13b428942f39b7234a452c422d8342181c696849501120bcc1c783c482c7058c0b6822c87af1f5c67c43af800e275a011c02300261da21d4c4270eb90e9606b864a86f3018c2454373885600c40e6819c86df10c4197c2d920010c4e03c82dd1ccd0bfe30c8a40859b10840e88629059a1d9217dc4210eca3a2a15ec42103a23c9a15dc1231c81020e03c8082856b3b6480b860907ea11aa14fc41b08da39446a74297883a109c68342958b6e1542131c4270e810986218873e82df05bc1444237806e3c44687422d808204aa112c9f30a9a1524608405f8c06139421882d9089214040c5849b06e60af402f8f2083f325dc5bd41e78b5a129c26e41b18dc63c6a0c2c49703cd05ce3978c8682df202442c4167918a21e440381658c72294a097c91513cd04a61618cbe81d710bc24140d180623af2067c015003a020a05fc2b506f502ce11681b8815f11944e9408588620a5a040c4a712c901f621f81b080f306140fe80790b2a283452d84ad00fa11644ad806701023b44245808513b610bc7e2828302ca02bc51381c1102902be0b2826304ca02ca042c1fd00fa02fc4ad407d830a01e42ca84ad14b6098c4ad808100fa2b340b78a2a80fb094403c8a5b030a1654256895b010207f403380850fea01f414c8401052a019c0429035047216940b985a104ca02bc6f489eb191e0cac502822514cd02be81a8f0d0b360dbc3be89cf11ba271a042c26304ca2cb203cc1f9010a01e4768818501a204bc04280791da204a203cc08508b206140fe895b00fa02042d1896d09163a8c06780eb046e02bc32d80790952023c0fe83311aea236203cc95b019e07f40428081091606142d1807d12da03ac057865b046e01e471b8fdd1d46100c22c8efb085e15542ab87171e9e0ea42b9882b05fe1c1446c40eb821236ba067c08512b607f405fc0811fbd02ce4b588d511f21dfc491408583f203ac4ad808100fa01e40c281fd017e059c31e82991dd20c4420284092066033c06e8085004614dc08d84a907ae023c199821110560ebc758858f0b2236d405986610e460a7a0b3c0eb04c2157c10e895b074a033c3c68261131203ac69480b3168e3a8c040807d00f2061405f812b135a05a408481670822037417d830510560de2130c95b074a033c3c680eb0102169c08d84a91aba180c4ad82bb01d6020403e8079030a07f406e8261011e34c465b83c5065e0c4c10d85e08b4f256c0758081030a04ac0b4810f02ce103461185a68bc323bc4af8ca08b4f04ac0848536874b03ac4ad808100fa17841d2855f0a321cc432d821d0102157c283903305323a8c29e81851aee3b2c3cf85a715f60592415c3c505fe0f2a2d3cfc30b4d1e7e44888d511f2288c6b643a592b601f404080eb03fa178403c8067030a0e9414c8ee9080a102406e80230a6e046c10883af0f3d14de0be8efa874b256c04080eb1056046c1d28211075f08bc29b8e40874b256c03c808101d620ac03e85e10952046c0788185112e1cc406e8261011e2cdc198891f12c20ebc1d2482b830a07f40be8897115e325a2f0c18502da04ac07f8731015d03ae4ad811d024602040fe80eb053210142048251019e0f5c57f440b8792389a15dc0811b46100415d40eb92b604740c2882b019e05d43c681f9049a3b2c1288123010201f403c8219086a0aec30181fd027e102c75885911a6203ac57f440b817e0f1419b83798e0a086c2f042bb81022fc46d182bb081610341eb83789057093412881f912b60204033882a965b224449188d5115e25ac3bf88f8905707f43cfc8911246235441588af12e223e40bd879e931302045f88da30576103432d495b830a04a4068812e8253061406882170251196e08783d70cb523664b188d912b60dfc4c44b21884e2b7a580ce35176d2bfe24588af16d62eac67a80d91a0e2b866c38bfc853f0a7c448466199322ce43308bd4924b073c0e68ae091f7249411d88fa95f723e411d8922906702247f548318e561ff4419846310612b5e1b1821e92db10442048486915f3994724896c87af061413083d6853f22bc45b88b5053e22a256acf6d1a71266e0ca8065005125e6219900088ef11dc56b492f929a3b8c163489f912a227c4bc430987360c2246cc83b133624bc56a88d891fb22945c888fd11412bde54d81f719d63daa573c0e914bd2b7e20e8c0f0846304220ec421083a106c6094985933a33b44c248dd9966237253fcd8f12ef11847c348dd8b7635cc6b588dc92eb342467a8bfd0dd62eaa4a7c8871cd1227e233846312ed1e464528383113d) (ReplayFast.packedGroup 6 0x10bc1ff8486868b00740dd43179a363f6a113c1e9004a089a013c02715a10be60138d2e85df009c35c42c5804e3b220aec02702b90aae01385d4837b009c300418b804e162a0adc0270d6d04460218d1c81c3038408841538e4206f20a0c96b197225c2073c42f09ea062a013c027070e27ba013c9e5028200e41e783cd14e20c8c0138a630aba3d2a013c14114e210941aa815314ae13e44f283d3079e009c53480e7148629741678317149e2b3c798839706ba0aac4b440e793ca050401c82c50989009e1aa842f02a6295c4f2814114e20c8c21284f907a60f3c18b8a4f159e3cc41cb802701ce0d744c582f91016062c224837a82a727940a08fef0b9e194c37b8a7082830d5451c843302820b044f2815305260d544bc8311065627bc531814902b60f3c1e883cd0a7a29741de83890d121a720adc3cf079a0ef41aa84330d3619e47f78f0514ad054e0a089e514e2293c500831d07a60bc469686c70cda18442f2858902a6056c2c184271db202747368d50856334cc7844141870e27941aa8a3913de0bbc53181490562401c4f28a6302920ac41aa83d3079e0eec1a28141107d0d164f28a6302920f44082834510710eee0a483cd10760d161928a7085630d5421983d3079e0f441e683bb051a14a4420872d10a2213c17b82b1068914a61e983d1107a041442143bb87a60f3c1e68829105e0fac41642ef87760c441958a4f14e20bbc3368611034228021ddc355086627bc68e804314ba3fcc52b8e871e090e1e10e8354850f0b3c20f828686ab279453a8a7106aa298c1dd86a10d9a1c2450e435594ea29c45008355147200e421183230f320a221aac35514ae004c5278a0107a60bc43bd866c86ab14a451c8561149e168c5318a5d06aa19ec344832b07a20f3404a82c1070d168e192867c8ac30f4c17886690b9e0d52294c03906461b921ddc3250775131629484c48abb194c0a48ffa862f0c5c1778665162114a66ab8f0e899f170438744cb807213162128f66897b1ffc61643918546341a1c0c011003616f21a1cb7b1ec627ea19ecbab1a0e2ff4213833b80760e42199c17f1f9909e62c78daa83730a7422c806705cd05ce1998251037205ca0e5c5a30a5215720dcc8cf0396218a0b9c279119e239c2d880790f8a05fc0dc88d510c60ccc012826b0c8e19042f586d30ece236c26581730a0e0f042b2880f0b620ccc2be83a7076e3f5c4704173919e239c13c8173066602c44708e43101d05ce22c85b100f21f140bf81b911aa218c03683330a7a14bc29685551196237c11d826b0c86191c30b862d0bfe07747078201043e203c0788511119a04dc37e8205029627c40b9427980f20ccc69482790b1e3ce213cc07906662a640ff41cb866608ec4658ddd0402203c466816511cd06e603c81ff11ce0ccc2df848100f21f140e585f109ce236c2b084c5015208e412788630372233c7d082788667233c29b83331c5e2382199c6b10666235c26788e6866714dc32483110d6201e46f886470cea190c376886311ca16dc26a82c10f8a00943838dcd074e0e0446f8dcb0686236c054872900ce0ccc175833d0676161c25e829d1dd628cc173865d0372116436585511ffa3102358c8cf110e2392324c8e511aa19241c288e11c5e14da324c8e51186238403c87c50b6a3ab43588649119e40bc43148c3918638bc47148c3919e01e43e288d511ca07e4443c24110c521be2598e0a90b3109c70e819c905722d444088c711211ffe595832318751fd67e087d78fae07040e78c388faf230c5db465b960a2c0c0e28b0c840f081c32d479f840e281a072c20701c90236103808c80bf081c02f42f3840e0bca066c2070199126e103849a8eff081c52c40dd840e03723bec20714c91c8610387208377081c0dd455b840e156a27ac20709e913fe10384fe8cff081c33f44a9840e12a21ffc20707fd0f6e10383da8e77081c39d41e1840e078202bc20700ad0f0610383c082eb081c0ba444f83ea113a3b4c1fb1c6d1d96394889a8eb303f41e2474593aa29f44fa89b88e83404c47747319776226444683b311291cbe4a7888710f51c8e0bc817b00f21f4a2cdc0430b351c6619187448177131c74880ba8e1b10c422482d9090d1b8e2188658880b07d47194225844a31bc5eb43a993f23a6a132c60d0d761012103c20718561c346c1826486b710ac1ad426593fe099453781ff09aa1c64506870d13b2070c4f18ed90c161b2c018842707521b8c3918f010dc60c441958d5114991c8e4f18ed90c1e178c53089ed064a1ffc1888f4114351c661d485110dc51c3676886e287531c3453782c1141a0ea44ff470d8dc6276416f8c2b040d004e19580128dc7081c53786e3092e286a371ca370dc613544ff803f02ed1b8e19189e28cc3112c5a1465b87fe1582325c1f719d6287a31ec31d1aa118e643788988c63036456a43d581ae0f52315c17b1e9918a66748d0b063a2dba2d0c4ef0eb112b609284ac8b37016c16d80828b2b103410581bc88df010c2d0445d887a0b24237401596d60c941518311002a2eac6808df51b262ff467a81a10c0e19e4108845d0015005600a83250546340467a839717fa3dfc6c380d70015005606c8ae08027364c32c8013002a267a29ac4271a950d6e01d89e71dce0d6c307447d844206fa037c00100dd0dd6307803b15b5))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc68c41a982be1b840d4415f81fa22740af81a990ce2df20afc23b120214bc52f89170402264c0b2883682a7061c76041358e0e201a07bc1f30f12054a074c1b51a75037621384871f3900d642980e90a7500a60af807903fe00a405a81871b56163c2c881f71ab637e2014c0290666057c03c81ff0c0600d402c81f300fe061c06e4035806a0ccc16e815f00f207fc748833f061607dc07b901e806b00a4199815f00f207fc1608a211aea04d40f48034826b03f413c8740806b35d42c48bd480530ccc16e815f00f207fc74882c10c06288403384590472048c08e84ad01fa01fc03d81871c4e16a480f8029074e0c2c0698d7509f200d444d87b70e5221f201acd750e4606a401a8239041e36040988134835324cc49589311bee1f4a09acd7504de1e74135818f0c86191c30b85ff03ba2a946a586070c1e189c23d81350b8a014c0d48c671b3a2e6a09ac13515723d5c6c3814c8667057c124c0fd0915057e0af8a21046b0f2c382420d9662002c63c415f8e361c3c18980790daa08340af8e910c4108361068447085e373c08682190469057e38d842f00f2180c38783130daa407c261848b0a0e019c22c87210e5a057c10c833282bf265c0af8755047e16cc29185510de21b6c6768985030209223aac99d06b2261a199c333192509264c18249130d1cb645088a30f6e0d6444d47218e421f2a36ac70f062601e40338459131a22744c787df06b226047488e3702e63f7436a89008e43241448188ff06b302a425c83588e1f1c3c38dc079144207fc0f483cb10ce1a244f88cbe8e1f1c3c0208b7300fe01e4217873f1e9e07dc0ff470f847201fc7688fdf18850cce7688cbd05820ccc71b8c5b03d22fe45248b670c9a34ac5208cfc8def342c5b78c01129633a2377c15d0c751b964de824111651b8644e824113211b363f887d504821eea15dc419047204346d58dc70b1e084415d46b984f23a4a05dcb4701751ade79b8ad68d6337e417945e58bca0cc2350c1cf116d1a766d4869b8abe22da2bdc57b039e073454640ad884202b2348c5690ee11a265ff8b1b17862fec6008a411a421c2233ecba9175a2c243848b948cf72ffc5528cc28cdb200c1dc88b8877b36b46eb83bc8c33294c3488e248b5f16bc30c8e5e8cd32c9459981c5162502be057897e8ccb0ee473a86ee87873f8c6ea83c286330c647f543818c060e0232ec0a103ed194e16087811a2e1e322b7ca6b116d131618e84c48a57073c50842078a56081a156c401055900d66c880348033120400c44fd8b7615ba1e6c03f0799033627e80cc81231b84048440983221022116c31d0459192601e8d3c8ad740742b543af80d20eba0b7c27f02dd162e3708ae6804f1364013449b8c0635c2206c2c1125d0ab620682ac855f2d74157447b8caa0a146624475970a073c5d543f7803237521d9c5950a390d3e5838f1e85430ecc6e4421b806e14ca0efc507043d072e1a782a08253068c675402f9c5e04a444e802f10ae3e94218858a805f227401781291da217c4749899517f206ee67d81cf192500be09488f703fa0c7c7fa84d50be21d046498c971932309c5698fa3083610fc16a804d114a11b453586c31bde176c0178b988253077c0e58def086606ec094812c83bf072c6f78a210259072e2f080450dc6157a0ddcf01200e157a0afc7e30fc9050e70d831b02923932094c59b1ff101de21584271a15015e1368e170add007e09b876a8033094403c81fb1c6e3f7407e847b109a00640af8b73019e3b4423a85bf0c0606ec10f8451043635d469883310d020f2c66b8cf90252258a00cc0790082399c091801f0396033c08d8077003214f407e8dbb0796219c1fb401f8082020c08f805708f611d42df85550286104c24d801f03bd050e23a85bf0c06039e27180e6803301e40678d4502460104041811f00ae1924301801905fa050a324ced1066118be317803f006e2d22317c81117c50ffe03c87ec816f0ffc52a8aa7005a2c5a047c0b70052023c69845998b320d22046c08d1ae11896585803b1a49180603c8054806b202458b80351701179675f808f811e05d222bc15b0d490ad61c78f0a81cb08ac07241b7884e0ad2072c07b024a06dc0f980e484cb0e843a241c99a52115a03ec26513cd001e3138613044607244d5800700f917862af8ed10259092611f8cee838f2af464c4005838e152411182490c5e18d431385db000a0f1a2eac42b0a923b7c1b945cf8a8e38a22deccf519f60dac66c45a78586277c6f58cc88b47060c1da881e8b2f3e6c649450d8a1a37822c5c75500221b8a10dc3a70f36086a2c4caa5188e32146cf8b348b0700fc4d04573807a00ec6e8456f8b6e16c44e9455d8f621f1c2ae409f8bc617d40a48325013d158612f825b04ba23aa1acc1810bc10a8e1ac82a31f4d15763e087d904761f32294cb09173a0c8c5d644f9866235d441b44f5a01e353a262c427046d0a8e2a282a3194d121e773860f000e1c6a0c5c625031508a60d286f50b0e08a2228c5550936039a1ffc039006600fc54142bf9a9a0afc2288572866730d40e08bf884fb16dc054833282bf057c13e43d984a2169c38b43d39dd2157a1e8ca8905962d5a1bfc83507b20dfc1c28998879f2e6464d86eb19210f360188a94877b061c3c443bb9eb615ba1c3c42905110d762cb8c9486ab) (q (ReplayFast.packedGroup 6 0x8c20d6cb9d18d231fc5f180e71982073c0d6853d1846090c0efc221044630b478b8e3519561c7c56e41ad99822f8c0e7824504be08841118f17185905560038219198905365f18037197e1c146a34007800e31a40d682111739001e0d68b9d010e2f8c01b8497084e06342778d4b1b3e181c30881e90c4e085c63f8007119232ec302816d0e863fb421b804708fa30b2003cbe3035a00dc2138d4b0c161b2c3848cbf0506183c2f1825318fe001c0a6817904f21042003c037084e352c30586cb0e12183c2f186071b3e13bc24b85f90bfa17fc6c286db0e02055400382790955001e25d8dfd1a3e3cac00386f482ab109c6a5860d0d76077c287854702a90a0e5f18037084e352c30586cb0e1232fc141860e852b32c46ba82b4835b2f8c24b80871b3e0a5415681e9051e182c3658709197e06b41618c6901ae361a161c20f18fe152465e41ad97c60a3c30686bb006e109c0d68e1f0a1e35d427783fd18d106b65f1828f0c1a18cc308860f0c0e03c428382c30402087c51681ad04e60bdc6588619072e03f43cb41ad97c6189c06b89ab044213bc0c685d10c0a06b40238437037e30b217bc2510ec50b0e63481651dfe083c110824718fd0ab65f186eb19750a565f1828f0c161b2c3848cbf006e183c2fa8d3f19760a0e2f18eef04f30c4477a8d7484ef021c7418a4084bf32ac660878d1c51071e188836515a6322459c81c7192a37d40098b9900e2324211dc57b1509089e3e48099080e204a10ac2cb191107065558afd158a2a2a0b1c909047624ea073c227043210bc07384490912058c096897900c610bc1138e6b01cd058e22483130032120a073c227043210bc073812d02c60fdc39f41638432039c0968ed102c630b461a8c31176e03ae1618aba81cf089c4bc816300f210bc0758041023e2134073808309fe0f042aa828300b2404c2818dbd185a30d46188c21176e169c61940eb844e25e410c842f06f21554075873f03f6085433040eb844e25e410c842f06f20a0c2ab884d1bae018c42a80eb058e3e941a481c082c7089c10c8163025a25e41bc82270432058c6eb842f0b3208640b1812d03463f741418557044e25e403180eb058e3e940e0c459112622d4434889506aa223c25c825f0a4e16e42b282f882c7089c03c8219085e3b444268d4502c6070400c83c1073200a20e0c219044e10bc426816300f2351476886031fc6122c2618e2f0381058e03c805502c60d220e0c42f0912111c1ed84d51fc608641cc830b1aea0dfc6498b6717f2338467e81c1129503ae07e80ea806300c456c87468453323459c8c99045a2f52113c21d0c060864217812d00f60b7c07384790902155c01482270d6210142588451065a13443ac42278432039c5b98079090207fc0fb842f0a32089a073c60301cd081614a86f31e99080e018817683bf109c69a40e7885e308c7a480e7090906d60bf817b0f5506ae05484b91afa38b20b4c5731701055625d85b309bd052e21380d08267084c63240bf908e24644a181070fda386431f8637137e3ad410086470bfe15a432086d302fe02fc1d38dd91b6e094407881de817f250c3f68919108e041c70c863f0c6e26fc72c86470bfe1bf40948eb50ad2190436986750bd604dc2dd817f0f061e1c12880bf0266055428386b506fa15f44da84a5094205a417b81ab0296035c2dd8ec71a6e031c05180a503ca19ac74141ab82921ccc35f8d9f170505a608385bb04b61fb43c1878702d104ce10e858c817f04cc08387ed1286246412888471c3218fc31b89bf1cb23ad410086470bfe1bf409485690c821b4c33a85bb02fe096c3c187870c06055428386b506fa26d425284a1017e05a64d184b91cf202a4705815b010e13c42e940bf8a32146c17b841507460e7c24f8169017e28520aace1904ee18fa099c9430fda246442381071c3226fc32385ff02fe03c46ec87450762211c3f68943020e246470c86470bfe04dc0bf80f10296025c31f8637137e396404386fd02523a3c75a82010cea1e0c3c386031bba35c448580470406172c3338f0b1c1a268c17b834a820f0ccc09989af04f2270445a823f138621244a28a530c8618b403c87ef0c7e041c0d58e0f0c821b4c31b86470bfe0ab42d5878b123615a437e8e590ee608146ac8408826721244e1813313760edc13c89c1116a0ccc11f8707128904ce13c89c1116a0ccc11f8221138616ac42480790fde061c4a282ad14a6190c323863f0c5a17ac6c281330ed603c46a98ec100ce1ca434b81b5134904ce11f815702aa04cc5aa82290cfe019c4d98172866709e44e089c30b5621244a282ad06663e5c48d433393860ab44248945116a09e44e082410b5601e43f781790132246c52986410da618fc31b86470bfe15a40b286911cb237642bf8d591b3a1b446a7430383fe07a46268ca3167a367c5ec42ad90920e9c1db8e27137509e64a280fd1376212472189c284df0264332426b8e0a04a20d4c24f0e2a14da0c9c18d03262f2a0afc52d1d11039e27280e6801b189c4d584ef001a1aca094c92d035201e40c3812907da07fa094c0790fbe24b40af8959113a03f4370817f13223d3432385eb0ece2604233806d0b6e04a43ce41b599d605ca0afc92d00f21f7c3b7815f0dc206a47178187131e37040ff8ee51302134c05e8e2708160d1c156839b0606) (ReplayFast.packedGroup 6 0x5e51786350bb6400416083c6801b001c0068217004a215c3fa811f002e05ac02e81f30efa114c6ad4017804a215c02287f500b2020c160859b002e12a409f88570fea016475c811f043a08442af8a6b0ab600bc0dd80ad00a626c41b58c6c815b32440e78cf480a726c406d85bd039e3222017cbf917ee2fbc06d8bca804b01140738ed108623e94225802501c6084437183110a1a00bc0f4814317861a2414d80ad078900be5bb8117022a36ea012ced102aa00bc0f481fb0e1a00940a18bd4804b0094505402f9da23e940c58155086238cc5bb8b4700c2084480c8b750ad6123c26a802f004a2aa45768a89159615244aa402f9da210c45ea8ad31926071c1014025839a2fe45fb8bef180e152406d8211179500360068007005e166c768802517de2ff4138843d00a62f0c03c8bf90002039410c8bff1796218460088b1036102b64798bf2800300042f78d2b178607a471f8bfe8003010c02c808305822fe47688bfd17aa15342cd8eb9170a2fbc21e800117ee0d8c5e580d713c203e2000c36b16be1a1c34685c70bee00041544053800e00340178ed1004a1fd45db81ed000e166c5f78053031e09c45c281e901ae2ffc4f0814c804b03340128ed103d20c6c7688ab31b3e05b2012c1e90276010c0f4802500b2166c03c81f30f3e04fc75c80e51da202b406980d701b20d8463840ad80763c0c05685f31a0e183429a41859a022ea463a80d701590396072878081db11d45cc40cd9da21fd4076804300b2166c75c807903d200940fd818501fa033468e832b06220f141c78229165e06260e78fce819b36e40c480cd01a63cdc13240cd834211d40e78193019906865cc835d019906160c287f4832705245b541898606073c680418588660eca076ced10fea016410f859b1d72061407686b6830b25d40e783ce805f00bc09641438316282c0e68c3e805f0034003802f02862e1468a8bff01ce30042118aa9041e2f2c43080d7030a14f47798b60830b083c5e580d703262c6c5ff8aa903d223dc5f78271009e09dc5e1414d978609dc58d4143978606445548bff170a34540f48b1b1482021c30e85f502862fdc0c2814d01ae07b20a6c5e30bea05342e841859cf609c41398bef17e636240098bcb0f2a3d420a6cb1b00d203cc22d879500262fca0a1c5f504ea036400085d0805f003401781e903e2050c0a3ce231a0d050e6cf83ac805f00340f48007005e310439b81430386282a0a1cd9f165500be22581f5086207a40fd8dcf0e1a156401780e70862373c29e8d1502862b2c0c48af4828704ec03b8d151a96183c2fa86071a56050c63c8c4516c2125c00481e4828704ec68a818903bd04ee5ca8bad1b3e2c22017c22b068a3dd200ec20d18f22a04622400d800e00342cd8ed1008600745f78bfd087a2f0c09d844f1c6a016429b8401010613541608bf917fe3fdc20d8497005e0c4425583b30d923a14600402f808638d42008ecb177a0934017413b803a3b445e181910b362fbc5fe843d04e22e144fe8043176e014c5ff89e1163601e420d8497010e07fc26a814302760c4418e8d1d17e630040098f0717ed04ee0438497095613d420486c7028a051c695900d030a290406a813b03d61bba00eced1003a0534559416d98be071460c414d9da200743fa831b1c36046410c8e3082870c6c7268143064a13d208cc03b051e183c3058d870bc61b2c06b820f034d00760218ed1089e3b2c71a80590a6e088421b8453010613540fe82c11c5e3fdc4f08a5f029a084c53580771a96183430586090c661b2c2e48469192e341c62f8d0916d6091c19a87091ca6154a006c0071a2a00345a381ad152e2e145ca8ba1039a07440278b991756083c07384311c662ddc5d68b09172e04645d78011003a068404386070c1605b43658ba50cfa196414d8361077e08b45d141ad9a2a06b45548bc3025a2d1c5f7804f04e206441078b1b1796021c06b85cd0be62d820d6c1ad02aa083c104415590ae039c0aa4209835a2d1c10c81de83e3317c0e88ac283bf063468a8d0b15ea318c66e8b6f18f6021c138804f1d4e06820d6cd15034a0a3c307860b0bea178c36581a701ae3c0a0d3cc79041a31145988a811e5613544db41a5841e04b2006c0071a2a39ec7d280e7188211cc0d68ab715862aa457a8a0b092e01dc6a581a5034e181c00681be835b06b47d28e7b01ce34540ef80770386352c30785f5041e308406b8b6083bf06b47d28c411cf6039c68a8bc318022c6c5db8497010e108c0ef88f717de09c422183d503db083c5e541ad835a2a5a0efc2511f4906fe1078aca835b2e140e18b8e83172ec464c415598022bd40e68c9a829b08ac76540cd8676108419e400798a2001c6614051831607c2003cbe3000e2d247768d2b0c0e0682003cb49000e331410e8be3000e33140738cc102aa31fc0e78ed90c1e17d401b8b9d00a23d441098c6880a3001c6628be3010e039c660815518fe073c76c860f0bc62e740a684970c0e34ac0f281e90c161b2c30686330bb634b43138037028a051c1098c6901ae09540d680510446077c11e8c2d08aa097a028cc6903d2039c6608be318fe073c1dd820919760fec27484f1145a11c40238051019a35340cb8c23037d03367e58f31052901460558c6918fe2f8c1dd8cbb092e109c51a8c2d03da0144177822f019a))) (q (ReplayFast.packedGroup 6 0x14fc2a586cb02b60fc437c809f0af903e60b680b1849a3b2a053cd07014e125c62f40a797fa341c01c8123175627840fd84d50012029c80b8a9d0019029e6838311204e010c08c8d1d1a11005e2108016807305ac01c80b101f207ec0b58039058217c40038a9903fa1e040068e2f0be2019c0fe88b7195a15742ef85b503020e141f286ab0bd2032c05382b710bd02c62cd8006807305ac13f859703f605ac13f878d016205ac160827f0f1a3bf427385c30b523fdc14e85f100ce07f401c831f206a32b42ae82d70bbd00e60b582cf00722fe20bbc30f178500e60b582cf03160b0413f878d1dfa139c2e185a91fee002401c85f103f607f426a8f610c1a18cc45b8b470a8232b42ae85df19fa05dc81f85dd0926124422b418b84fe00241919027059e33f20b5c1fb09aa00240b5819304fe39148118323204e3efc0e78f610c1217240c5419382d6003400383110be22a6445b811114d5063e2cd8bee82d707ec26a800902d600dc01c8bfd178600340c7416b82d600340c98bc318c2317c210819f18ee405a0c9c18f17fa3aac683418f831e2ffc14f8437087e2c020c7c4211a1e182c30486cb0b92353c0c5cecd030b4054066416b9c8a0a1432b86510c221b2c0b58d4f1a0e2ffc64c81cf033d05ae5e18c5f093a31220b0ca41178503ae61a81af19a900d63d98e530f7900260c58b6f1636002401a8b6b039e05aa01ac18b006900260c58b6f030a2c6c0048f610c12172407584d5085a05845ab818f202a0c7c595418f80120b3c5b3418b83162a24004818f0c1e195451f8b66831f00247ae8b1a8317062c59c818f041e2cc20c7c0eb001209fc0c58b3902462c2471780d70e4e0c4411a418b96ce152458d8239001203ac2958b6b003222dc3b48792819f01e4067416b84322ce2075c00916362d9c0b580eb16ad05ae0b5818b167200245b38b1b151207343a5418b82d62ce45b38b1b0012062c2958b6a83172c6c0048029062227c20b5cb6704a2062c0918b0902d60b74245416b80122c6c5b582cf0d061c740b58b3083172d9c0048a8905a22aec58d400996362d9c0128b0903162dbc0068b49001214f42a28b6b1da223dc54483d106b500265b680251612062c5b7800d1636279c30785f516ce3c0c06b8b310012183435d868b0c0e34b41ba8b6516920fcc2bc8b6900262d6c1b18f7f06d20e3c1c48feb07ba29120c5cb1b004a2c241098b3101ae00347738421030b039c5b5416b96d60c6c0e78d891671055613f800c821b0264738410b912e042c11c83bd021608e4086818f0916215c43d87fd1c862262085c06702d601e4086810b125221ec3e88927124204ec6fb410b80f204340aa897d02fe09b432385eb1ad2042a0b5c0791a8a225c0c281b3093608e405e84d302d61ddc0c5416b924605ac81a824112dd063e12b8894831714e41a44185912e08e4656859d11ea07da0b5c96f04822e4a086c10d0c0608e41e18431000e05ac0c588bc821b225c08681fd047217c46568e4104020614264878109ce001c0b585c312c6062e55d8e06830b215c3fe88751132059443d416b800e0c4455284d50cf62f0c24b862f060105563da82410fb905364fd8e0b012e129466f413b82f205fc40941219c2235a2072c00d116d02fe03c80be805f0394090802e825711145a540e584a2039208ace3903ed039608a802f025a010c1c0800105be36e4301812b021e04242af8f37074203947eb8745030a2fea017c02f02290396072813a829701e427f4143975234145fd8cf300fb10ac03e413b842609442f0400184a2000408a811785be04b4017c27f0009000608a800104fe00ba000c1150abe10cc07e8d29058201e4301853d025a2dcc021829b1fee27840ff81f707b210dc13f800d022e398c0004115822a157c4bc8433053204b208ac4312002045208bcb6b1a0e33941168bfc822b04b476883d281f3325c64482c91925039613f802481c70b5418890210026025467840e196362ffc1928bfa81b7209c5fc40cd99b62d1c61d40b584fe04c4212841f01ce341a058cb470fe902b67c684da8123378c609406188c2119445b405d911214bc07380b0808b129c1a7403581ce2dba012c007001a00bc4bc82170a220092017c217000b0874003800d000a0094160802f05be0b645fc8aed19aa013c0a58cfc805f00bc02e821d0a7a0654022821714d610c447b86e306ee130c74984131b8a0bf401a405d805e085c10e8a6b08963b4428689dc805f00bc45b405388621222017c02f058225e410b855f164e163413081fb0b7e2f1a017c217005e22dc10e80450abe2c9c2c684310dc6014c0238061042240645bb81e9141619ac03985d70bb234ac304819917fe38fc5e1405388961dfc71984f70b1e038405a8dad012100be091821d1da21a6a002c00d000e08740028217004b157c2b7401788362ffa002c431042e08741088ed1000a30d46498aed19fe31cc5fc83730446181c3098e9b065e3352002ced1002e0dbc0028ad3156e2b2c5728aa91512088c01b8e9b0c2a3c72002c0250cd600bc5ea8bb71796301c002402f8856067430785db005e369c618402f8856067430686330c1e176c0178da7145e31b2017c42b042a1d72012c549184e2b4c10a89d117a9005e768843119362bd461e8c7b180219ac11180170a7a23dc66e83a91b4d) (q (ReplayFast.packedGroup 6 0x5244fb4033801200e4006801501ce01dc687860b0d96009400c801709aa340c5778ba918ba353c01982c1016100ce00b8d030012135401c800d002a039c03b8d0f0c161b2c0128c5d1a9e0c445d4801915de001c0fd8085002238cc61b804d0066018c7978c948067005401c800d004a039c00b84d500ee0024687860b0d96340c31e8ce3000e00cc29e8143002a006400b84e300be0f5a019c01501ce005c6828d03001200e400680771a1e181c0038037031a135447b8053116e335c21b827118ba125c07d8262803b00540038ed1004a3454006801709aa2ea45c28bad03de2eba00bc01d031a006400b83a7002a07f426a800901ce00e401b8077000e0034012819d175a2a5c5d786070c1e182c69585e30d9618f45d18013174a2e9c13a84ed0baa2e5424b808714823bb435982630aee00cc44084bf1f26283c31f8441058900ce3d983210135007600c8017170a009413f8e07155200cc5ff84d502ed005e00c8017074e005400480e71a26007402a8a6d15e62ffc685818d007201dc1478007001a181c307832b1a5634b433c85e319ce027413982370112030c060814500de06f40ae8c610d3219dc31d86a31b623c2c045849900e204f202ac01d1a2600540738009002e0e9c26a8055000e003419586f7012a405c24a849718ad02562118d13001213544fe8aa917e609cc24a85a51aa211ac04480c301821b1c0a28d2b1a5a19e41788feb178606440f28b4d0ada01bc0de815d0d3219dc31d839300e313046b281cb1dc101be02580d50b89015626a806e803b344c00b83a709aa007402a800d00df00e40bb4055874e21f47298e2f114100760048af317fe318401c800d0e7a21f406188a716b221da00bc015002e2bcc00480e717fe342c03b8039051e003430785f5000602640374017862200540048323000e005c5548e2b17f2004c5fb80710ea22fba00bc01500120c8c003800d063a344c07384d5084e067430686bb003a005c13183f9092e145400a80e718c5007657a8ae900261bac5754017802a00241918007063a039c00b8c6318ae004c3758c58802f109c0048323001a344c0ce860b0d96183c2fa86071a5603c41d381fd1dda005c2078e531c5e04b40b387bd01e608e412980c304dd005e07884d501ae069400e4015802e13546838bfd18be125c00c803915e2001c00680151f1501466008b85009f05c45e54017809e00e4012804f0072003422c801900aa005c54b80cd174d005e0048055013e0c9418884d5002e013c01c800d1a1e182c365863d0c1217243038d2b000e00dc00c80bb04c6038c7768a4104ba15a40538ae915de004c575827501b2403405580950582405423683ef087210ec2d58050814f029c16a809f009e00e4003902115f2004c48640a7809e00e40068459014e0152071c04f0072003422c801900aa2b0c62d80cd85aa029a05dc00900aa0c940278039001a005c68786090b92001c00c84d507ea125c2368ac318ba0b04071409f809e002401c800d002e343c30485c90c161b2c00c805509aa405c6a783f5158611b416a8c5a809f00640278aa905aa2fe2027c0f5004a2e14006800700120064554802d03f6005c26a809f01c238ac06680130d7a2fdc13a80d917864034027804d0175027e07a800d03f6015400b84d5019a027c36040f580322aa4004805509aa0b4c36e8bc2819b3b3480a80bb97de2d1c5db405597fe00e4006842109aa33f400481fb003200dc57982d5033e0b3402a8608816700945cc40b1801203440588b40814f002426a8ed90c121724213846d07ea405c30785db0072009401b80a71ed201cc058c099075d029e0048ed90c121724213801903f6135454b8bab059a40545d08b47171d018e0318039001a006476281be80c700e40068009006e037201cc27f007200640fd8009129a00dc26a8063014e051c1918301092e07c2053c42d09aa343c3a686091a0e1d8466d4063885a0a745a38e7b1a1e1d343048d0700ab306c066403984fe0064004803913e20c8c5874039954a00e4216827f003235bc6bc80550eba1ffa02ac705062207ec05d80b301ea0f6a01cc27f00c6006600c80391da218bc00384d513e205dc5ff401983fa00e405382c100323f8c6a28ed10c5e001c073800906220c8c6bc870520520c2c51e830d098e015467b838f008218c429440a78072029c7688abb000d029e01c8ed1000e039c09884d500122ffc70384cb0ca2027e3658d4f178500e626a80090072048c4f0809f17fe029c006832302ed029e01c80a7013e03e45fc8bff002e07ec26a8009023a04645f7846d0d7a1b0c36085c70c26195436584cb000e04940588bb6824b2ffc26a80090e6a0a9c0d78bf7024a38ac00980e0824b35446a78622823b00e4053809f01f2048c4f081fb09aa166c5a380071c0e2a4c5db40f997f2036c164818e813f029c00b8039024627840fd84d5013e2eb467e80f9033e18242e4811d059e0b24003859b19b5047617d818481f3003455982cf1d9608ac38e8c78813f00e409189e109aa002407c809f092e405c187800c81f3029c00b8039023a049409189e103f6135400483110646001c006859b033e18242e4811901f211b208cc4371c6a291a07cc2c10ef1027e0538039024627840fd84d5001228645ca8c5b01f2067c80b81b70c1e182c24984910a8a) (ReplayFast.packedGroup 6 0x136466885790aea13ac251827b08ae147a069c003044a157c01dc27f01c9000e0f2859303ca157c160800300761a84665403b85b6000c0f282c10c4a33fc67d815d19a9000e001855f01da22da001c1e500760a5c2af82c101a609fc3508d4b0c1e18342fa868b0d76000c1c6800d1a12092c72183f281a700ec2af82971a962aec30785f50d163cd4781838b01a60da435086b7198d07ae05c8a4083cb2f541608067157600920f0cbb90a9a2f7a0efc5b306b215342b1401d8a7a00720e5c2e10d8a34420e4c0250a2e37b45cc41bb809e157a00ec01d12b905361cb8f311c02104c3744139868e060a06eceb51bb208047be40af92e206ec23380ae813f05fc7098266809b03f442e804d111603f472988c480fb07dc0c1404d81fa06fc2d6809f0ff601f4026833901131fec40380870112005204fc0fd010e06fc29e809f1c8603740a6887f027216bc0944139837e16b40c184e1068e220c1758138829b3a6435586db0bd20edc2d684b901523a744f486731ad2137404b8500813f03f4043853d037e027c442807d1c3201343238339097239e45b18675029a0052026c04d100e2174729404d9c8622ac0c184e1068e0134460407d81fa072403e88a0839303f40438045837e19b402241c780c206fa04dce910305005600a809a81130054044412b802a04aa0b6c01502d9071600a8248820f005408340bf802a02fa014c015005106fe00a88b4815f00540574057802a015a0dec01509f9051e00a81468377005431c41b7802a09820dac015113d06ce00a88308363005445741af802a1cba0a2c015028906b600a84028353005439541a7802a3f7a0d2c0150e9d068600a8950833f00544684197802a24e20cac0151351064e00a89a683230054410418f802a244a042c015010905ae00a875a82b700543af413f802a255a09ac2510abd02ce0598135115609f444241358b6a1c1c1f180a910fd04ce02d812c825f363c13485b110b5036633680b3027e026409a40b381ba1c1c04f40a5814a032a03ece43106d0096003801395a632640068013004a32345ea8ed1192e28a46498b99007601f40cf8607016614f42a2853f14d63b3c6488ee905820b6c64482fb0cf200ec24a80d906d60a941ab815b10b102ce7688c9717aa2e6401d819f0c12172420d8c9308ba166c644407d97aa131400440139da2325c20d800d0086004c64d8e03004a0d745cc8bd50d3e04ca009cc9717aa00346498545002632542bc802517aa04bc5cc4013801a004c648807d0165052e18e88328287219c1e58476822335a477282bd0685037e10b805a811f0054245405b80b603f400883bd060e292c20688971f7e04a202dc1870082052c6d580df0246046c02081870b2204440a1805b011d04462e0858f00820054014818707d20024183830907920444094805b00b231f43c68cad02d5056e2d58567076215f437f86f90dda056c26b8550817307a40c1401b8172060a008c0110036061c07c418d8b0e193a086c1790219060e00a853682bb073c2e7400180020ba208cc4a719f9032618b80c8810f04640c1808702b9062e0e4811c830b28c41f08a728243197c54d4089916a09b432386450bd619d436d88a90162394c3368eaf1c1a13cc016880d01120eac1588318813722d404d80e1100e20043fd874f1c29026e0c2888b013622b40908e18830b061406e887f110a02a41db850a830b386472186471156211404f4177874a2f2a027c0e7009e05dc00a82dd0d0206a4245404f9da2001c0bb8131002a00a41888d91051219342e389f118022e1440a8bef009e06141b48d63176d013e768800702ee04c400a802906223644144864d0b8e30045c28bf9102a2fbc0c28bb70e6a2fdc1b1804f1801061676880070e9237e45e582210c9105de7688007002a00a418889f11da2001c0c28459180205dc5fc4185802a00a41888ed1188505de2a48d9102ee141c00a8029062209fc4f880150052005c43041778852005428986e70caa0a2418880291daa2ff20b7c4b90db1021e0bf808682d3160c1e6816880f3180c53b403580f200d20b6c079036905ae03c822682c701e4366416180f2194a046c6030119023e301808e82bb01e42d141498c060d9a0a3c0791055051603c87be8287180c4e5413f80f2103a09ec0790ab9049603c8d44823b180c38b411980f20ed2088c603027d03ee03c8e6681f3180c24640f58c06105a079c60303c1038e03c87b681c301e43d040dd80f21eca06ac0790f9d033603c87b8818701e43f440c180f21ed205dc0790fcd02c603c87ba815701e43ea40a780f21faa04fc0790f79027603c87e0813701e43e1409580f21e8a045c0790f59021e03c87a8810b01e43fb407780f21e9a038c0790f4901be03c87f280c701e43ed405580aa133a015c311086637bc13f800d1a3a044410c829300562b4c5cc8c99058203745ea405f8a0a3d7a02ac0e7032d014e7748330809b0bac30c403980f21eba01bc17f015900ce44a887b142e394a00ec163047e09044784019985e333c6358b53173d005e10882130622005403c8007026200240b7864d03fe34ac0f489f102c22ffa00ac01509aa005c004801901ce00cc5ff80e117f62aa4600866b1ffa1b3c2f18655070e00740a48eef178500ce00a80e7001200e403b800d1a1e183c019866d003a)))) (q (q (ReplayFast.packedGroup 6 0x21404580c300c2280a016c001030600e445b82c1057201bc01b806d005900de042808b14063a44061402d858200e40c182b90002018c0de8f930c8e17ac45b87670c8a1b6c321861702fe023c03781e900d600dc03481a30f3a0aec016406f858222dc03080af0352021452986470bd61d9c035ce91032900e607282c1011e060c00081e90b6e00e4083806b00de0384406817f04da02b432384a7094217ac0638c5f04362ff2037c06b030600e408380010b6e0394120812f0c86191c32286170bd61b6c03b816f034633ac038817f00d101ae000817b00c6060c01c81070b6e03940c3826d0c86191c30b862d0bd601bc0d18077016202b4065815702b20204389806b1d4a22e42bc876b01e205f46a98870810300e403181830582041c000817b0b6e09b4321861700de068c03b8239012a049406780830eee024a03bc241205501be000817b0b6e09b432286db0c8e17ac0728a0319d602ec034c4df03ea032a01cc10700ce00040c180e500c60b0404780690472026c01c806f0596026405d816f097225ec36f81511d1901be000823914fd00e603380e50582037c0a9806f12ee18ac01c8077106e1484040406f870601bc03b809d02f6129c056409b80ce000407281870582023c03681f90706051c04c80df1d8222fc4028bed0f2102661a38e2706560e52034c06700c601a4036809580c6060c1608a4b01270ae4748814680d3000403482411caa292c32186ed0eda029a034ca4b0002060c07282c101c2280c38880cc80c7018c000806904821ab4031818300d20ffc000808704823d3432385eb03420394036876716aa1e7405081a319d607dc0c9886f108101a6000808700c603940df806900d6024c2c3854311da382c40340938002039404381bf058201ac11c81a104da190c376854f070a22ec4398e7302cd01ae0c6820480d30b04031808f0a0e06fc0c181e90342000404380e5015a09b459086470c7e19142ff86370db61b6425b8ed7100e1ce446288790a1215e472c861f1cc1018e0008a251ca626f2016c06d005a07646cf8ac6801f24941b640019032024c055809b001e06044a48eb30d4a1a3c704834d0002197c49f4001812602ac000800f020e06044a48eb30d4a1a3c71282eb1c1219c41b589fb027224da007c1071292003c04980ab034a220403186ab0bd21a9433881811cba04a44a08819076e01a4491806d08ca167c06580a5126e02846474069876e05cc4a081290302138449b8d6913f606e44f440639d322062007c949012602ac0c0844d0b0a0a82000c00f0126000440e83c519f100b603680c68003220405a8001015601b44914001805a02540c180b5110201a403580930302018c01680010582026c0c887251fb6032435486a702b2028c05486850cde205c270815f025208cc40d84a7089a0f7c19383290b0e12d425b845f01aa07b41b84063904a00b60008093034a220404c813f00c600b40648157015224f427086fb02510266049800101560edc0d283e302ae1c0a000c001030500b60d2813f00c6234c1ce8fda800302d40338093013602ac0168da50132064441284a707be343422c8000805b024c0d2800f010e02d405583e50d561b6c016838f025213840698191102e031441240d3812602ac069816b02b604fc292818e81a702ac09484e1001e021c1c78093034a2204069893d09723a5c7028e77092a052c22f8d2281a7138404981a5001e021c1f286a70bf602d4055809b00ce0edc06989e91d0e0c5448840d38136019c440845903a6324c12782e71a2e3e22062c18109723a5c70281e70562052a05ac093016a034c0c181a50ac6064440b882509c2031206ac6af0b8e36fa069c0b50129031608c8128816b02ac0498183034a0314094856309c224da052c4b31d02065c269819e8137003c4a189470156041c4408463013604a440c8949076e3a6406989e90d4a05cc49b868f068e13841758e251281026e0078311139a0604083888108c636846f986a70bf607fc08385b907c6055c0a788188127250c007c0fd001e248c007809304fe06bc047809b17be04a204dc00f012609fc047831113e2036a04bcd9f18a5024e0068880801f003c08340798e2a060a007c0ab00f204a406a83eb020a2524160888101fa20643ab8753127e25044a3800d0306026c0bc8521016a0a041a3829d0cae0bac71280090d261a5404980970d0a17a4052800f02060d441b840d5815624dc03c81291102003413f894901ee0a7406a845908c60ba403380fd0bce05e441140f78b5a0b8422c81ef0355035625c89fb1af6347a03cc0790622102a03cc07901fa251a03cc107030e220406a8e270306003405e834704fe15c4182839b01ee05d425e81091c0e002403c81c306462bca06ac5b31102118c40c8201094e0ee426d86d70da615fc06a810d12210806031810d127907fe191800c83fb061c087837b1d860ddc29883bf06bd05c610c8217041e30445c48171179d039629e80e483f710cc02c80fd0765020e02c804100f2020a086c10d0bda33b20fac4b30cb907ce278861e83e336e4073858c814b01a405241ef85d60cc20f6c1ed05ea34b46df41ed86a636fa0e3c1e515a50576675818281cb119c0e340d389762a4201ec00317fa000c069822515be0b040038b8517fe2fe44fe8c01020e00f44878d8d09ae) (q (ReplayFast.packedGroup 6 0x1407381310082352a00ec003003e2954018800f05820c440df8e4b116e16cc0c181e900020664303860f1a56176c00c87471abe01d40398f93008e191c33a89fb003a00d41de82e4806b366c42e8e53115500760388dd319d60074612401f8062000c03080390062007c05c8058803f003c00181bf116e16cc0c18053025a0a3401c800301e203fc157801f1496282200fc00110ba022401a8e53003d014e00081bf19d6014c2c88dab010e2174044826d1ca6191c31f8641118a016c43c403184a200c4188800f05822a94003406f800610746178a411651012e3ae825b116e03445a08049009605fc75282ab10ca04dc3fc4031801e00c41268d170072000c1734031842e08640c18239001e05740018039052e07a400081bd00e200c43ba806f156900c60f480010582000c0df88b71c7207dc25985911b56021c42e80150c9e358405980311b3e2b22007c0790622000c0c181e90106016401c80e714aa04c46a586071a5627c40074059800608ec0c4805915a5020e04180fd000206fc2dd808710ba09b472986470c7e190443c8807118a016e2ff86370da6016a041c02d112101e60d3818303d2000411c83110006085c10c806d1a2a0a5c3238d4b0bd6181c6958083010a2a94021807881070214000823900da191c2f5818302aa01e60418078810b09440164083849a1c52040c1e90006282a03cc10700020304447813b022101de6238a41190901c6108820f00550166001823b03a232946cf8c4e80a7000c0934043800600640e880708083181c695800e8027004c6b7402b800604b200cca8715c629045604013839a3efa007c00f039a2cd464281eb188d003e0018a8715c607ac5604005801e000e0098003003209fc091800480270064001812300ce09fc009802f00d5009609180408033000c0918019004a00a4015807b03ca013400088b7011a084410e823d054610d42c5886a8057009401480030032037c00b802d00d61cc2012c0030246018c02083110006048c00c8067004a005e09180830305000e0338019000608e40008251116e16dc02180170306013c12680530b363a4402c807f13c200240cc86070c2603646d58e270d7216440158d411b8500ae12882390056166c74881e9116e03ac10780ef029a0e442a2862880b31d9407140538582006434180068087000c00c8251002e060c0f4807b116e013c021859b00a6389c6d583bf0b1e01642ca81fb02260a5c0cd86071a5600244ba890d0a8a342c5208c6280b3014c6d58591000600640c180010472019c0fb80a1013e02c2029c0190306010c2cd80671d220052021c0170582006402c4017800609441268001003222dc11c8067005a1ff4060813b0c56191c2f58d6900f2223a001c04f002e000c0298433008601dc0c3877700f62dcc6d580fd03060ecc39d859109f603ba03bc017009e000c03b807f1a3a014e00b8019009a013c1608067038e22dc0f0805280ef019c00b81c7009e000c00c807705b60a2c0df804d000222dc0c1823d1d22020409e85df03be21b2040c20b0a3901de00c8077002d0056043801480ef0b0402cc31100a7392c003401780b2014c00b801901fa06fc000802d12e222343fe8bed0181014e0298059809e00fa029c0590032014c00383cb0e0a00b47254059809e00640338087030600cc00a8ceb0f1a1c5454d83e70abd014e027803f002d0096016806b1c96009201fc06704fe004c1e9806a802f00fc06780190622013c00b8007043e392c19b8053159e00b43c681830cbe2fc41a0864a807f033c00c8311009e11bc19b8331002e001c10f8e4b159e00b4090878c8033055400c8081007e013c020c0cf024a010408f807701e500fe00c80591926019c012803f02aa3d74307865513e20a1c33140598032060c040806b039e055447a81351a5207dc02c82f30b1e021455d82131c820582041c0cf024a01043c2808301f604d4266818a8103060c00c815500ce0b040e381cf01022aec042c1e900e102060148063009d006611c800102aa019c126825100da190c30b80190346076c36281b080330944016812302aa086455d8001037a083c0c181e9009e04c400c806f12e501de092802901ce023c0d68935164e1802038cccf012e2d3a037c001092e367c32d8de70cd20a3c06b84ef0c0e183419d8d2b0d76078c3858f9680db099c72a816c80d7060c016810a80b715a402d405f894a15a40b281f304b1016e06e85071b6d01560c1803900d60b8c02a80e7164e07c4036847903d2016c53c82b300e2127c03782bf1a76017c19b8867009a1a2457781cd192901c6073805b00d62c9c23c847f01d201be5fa812680b701ac01c82e300aa039c59384791426366c01c805a80ab01ac0f880e708fe00e42e0805d00aa060c0a482e30e2a0a42036c12d00d700a401c833100d601ec046406b81ce06ea034ce53017d018e08f807b0236179424d405b879609aa01cc05b022e00e2030c02f0259016e01c800104fe00340df85bb05b2060c748823908b2395432286db09be12e4454403981ce023c0db85111da2060c0958114806f00bc016401f803e21e2016c063005a00dc0a98217149500de016810f00c600e41608067030600040de805b0472093466680370c9607dc2ce8e9280b7033c092877700b623d4041864b03f900de05080bd1d6e) (ReplayFast.packedGroup 5 0x9e15c8172804323d40b9401f9c4205ca00ec78502e500660fb81728007000c5e9401580062f6a009c0031629003e0018bdc801b000c5e0400b8006075a004c003001200140f2800b042208741128003026a22dc03d808d000200ec21a8b190662162c483400b800a00240c188f5007a084c0058d29009a377403e81550d89002e001803d03ca019c005800f1c0e003467587d70029003617082130582345c5288d4d1b3623f4001800d02ee03b2007c06704fe166c748800d0029002e01e88f500f601fc3bb81871b8e05f407a81cb00fe380c7134009800a00242af821d02590026004821d000a04b2004c003000a089445b8a9f025a36b4108810101fe0b9c68b899b00ca0ef415f85810285001e0018051000d00160018bf9000a000c10c8251139222da002c003000a094401680670472083c10b821903062b7c0f4800100da190c30b81d503ba10fc0aa800b00122afc5f440098006085c1078009163a2f945c387191799002e0018c7b175e37945f54009847201b431f8251049a15842a289c5123a041c3c7884b004e017c00440058006083c10b821903062b7c0f480011a2a002c188801d000a055475d8019001e004c0108497148214cc231861d1a56195434586c7099612bc721838d17c900760018a83156207045578aad1546186c550401380062f145e48b7f1bc62efa005c003030607a410c8217041e055475d8013000a0064007812900060c8c0058b8117ca378c5f54019800605c45f3401380063aec55881c1155a2a8c54785a1154d003e0018c09179602445c5400580062c0c5918b13163e378c58e4003800a003c00e81290072000c00982c1026608d2009c005003a039c00080130252000c01c8a550262352c3038d2b030607a400f86830031007e0df85bb01a22d04024817f008a254c71d40138006007401c80e714aa04c46a586071a56060c0f4801f13e200e400780030025007e00780030032073403b8b34803b007410e800f005500760078005030607a402c81bf000216ec2af869d116e05140c28f931b3e18fc31b8ea1094e254a007c251042e007401c800f0432000c68a81311a96181c695818303d200b40478abb0032070c03780390006093471e401d8306003c0f482170006345410c82971a96181c6958251005a007455d8042803b0554007c217037e08e4001800f007208640b48131033a09341288607005a00040c18d2b1caa07a434186430c7e0064316804a801f08640c181bf04a20004016824d04720a5c72a86430c7e18b40258080800b00c400782c10622007c00e8055009a2a94002401d8006007c52a8031001e0b04188801d154a))) (q (ReplayFast.packedGroup 3 0x2e40038005000600240008021025a157c69483d3042600646ee8d170f1a05040344009800200b40158971002a06d45a281b2800f000c0e280b9000a1ddc0018027030e0084096817d003e019c01f878d000e225c2af8db90b82081c08e40078392003c00682ff0025001600281a700070024001804f005200e40314003800e375c01a8211001200e405b805508b2000401d8dd300fa12cc20c800f00063efc009800d061e382c176403b8002015422c81a30896143404380570c86185c4b3800b048228940b18a7b0dc900d60968007842e002410c80390582083c0034031842e08742af4023804605ca015c10b02e5) (q (ReplayFast.packedGroup 2 0x1a000c00f01ce11640048007020200140088007000600240a0808701720074000810712e216b4002821104da37743218617164e00cc729801911f6068c00540118172039c0c3805d01f22c9c00884f70045003e0048031000d003601b894c8013000c047800500d606c400a4007800e0014027812c800f) (ReplayFast.packedGroup 1 0xc0038009005e000401280168003001c07f80090202006c00580b901ce000401780050422377459382c71a2e0062005c001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21161 : (runProg 6 (evenMask 217) (s21161,get4 s21161 0) p21161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6321 := (m.poolC false [20, 39] [30] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h76 h82 h84 h86 h88 h90 h94 h104 h106 h108
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5065 u78 78) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1235,Z1235⟩,⟨(R u113 Z2525 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨(R u76 Z185 76),(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1733 u42 42),(R Z6713 u70 70),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2690,(R Z7647 u108 108),Z2690,Z2690⟩,Z3704⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R (R Z5618 u42 42) u106 106),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1907,(R Z6881 u118 118),Z1907,Z1907⟩,⟨(R u113 Z2955 113),(R (R Z7827 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨(R u15 Z767 15),(R (R Z5789 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2248,(R Z7043 u82 82),Z2248,Z2248⟩,(R u63 Z3234 63),(R (R Z4652 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5145 u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,Z6416,Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R (R Z7325 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3536⟩,⟨⟨Z300,(R Z5281 u84 84),Z300,Z300⟩,⟨Z1782,(R (R Z6749 u82 82) u85 85),Z1782,Z1782⟩,⟨Z2755,Z7682,Z2755,Z2755⟩,Z3746⟩,⟨⟨(R u76 Z603 76),(R Z5709 u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1942,(R (R (R Z6915 u70 70) u82 82) u118 118),Z1942,Z1942⟩,(R u63 Z3024 63),Z4042⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5818 u42 42) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2344,(R (R Z7138 u40 40) u104 104),Z2344,Z2344⟩,(R u127 Z3259 127),(R (R Z4751 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5168 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1412,Z6568,Z1412,Z1412⟩,⟨(R u49 Z2609 49),(R Z7395 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3615⟩,⟨⟨Z354,(R Z5303 u84 84),Z354,Z354⟩,⟨Z1818,(R Z6783 u85 85),Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R (R Z7751 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3795⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2016,(R (R Z6980 u70 70) u118 118),Z2016,Z2016⟩,Z3080,(R Z4426 u96 96)⟩,⟨⟨Z972,(R (R Z5850 u42 42) u106 106),Z972,Z972⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z7190 u82 82) u85 85),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,(R u127 Z3296 127),(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5213 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6638 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2664,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z2664,Z2664⟩,Z3651⟩,⟨⟨(R u65 Z440 65),(R (R Z5490 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6845,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7798 u40 40) u104 104) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3832⟩,⟨⟨(R u79 Z743 79),Z5759,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2131 u106 106),(R (R Z7014 u70 70) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3122 u108 108),(R Z4546 u96 96)⟩,⟨⟨Z1038,(R Z6068 u70 70),Z1038,Z1038⟩,⟨Z2477,(R Z7249 u82 82),Z2477,Z2477⟩,Z3375,Z4870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5070 u78 78) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1259 u26 26),Z6256,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R u1 Z201 1),(R (R Z5266 u84 84) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1737 u42 42),(R (R (R Z6724 u40 40) u70 70) u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2697 u84 84),(R (R Z7653 u40 40) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3726⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5630,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1919,(R (R (R Z6894 u40 40) u70 70) u104 104),Z1919,Z1919⟩,⟨Z2966,(R (R Z7831 u40 40) u104 104),Z2966,Z2966⟩,Z3885⟩,⟨⟨(R u79 Z793 79),(R (R Z5796 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z7050 u82 82),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,(R u63 Z3244 63),(R (R Z4662 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5149 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1366,(R (R Z6465 u40 40) u104 104),Z1366,Z1366⟩,⟨(R u49 Z2549 49),(R Z7338 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3560⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1789,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1789,Z1789⟩,⟨(R Z2775 u22 22),Z7733,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3760⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5715 u96 96),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1950 u40 40),(R Z6922 u70 70),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z3045 127),(R Z4158 u78 78)⟩,⟨⟨Z925,Z5835,Z925,Z925⟩,⟨Z2350,(R (R Z7154 u40 40) u104 104),Z2350,Z2350⟩,Z3264,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5175 u42 42) u78 78) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6584 u108 108),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2623 113),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3619⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5312 u84 84) u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1826,Z6810,Z1826,Z1826⟩,⟨(R u127 Z2841 127),(R Z7757 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3811⟩,⟨⟨Z689,(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),Z689,Z689⟩,⟨(R Z2028 u104 104),(R (R (R Z6994 u40 40) u70 70) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3087,Z4462⟩,⟨⟨Z979,Z5858,Z979,Z979⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z7201 u82 82) u85 85),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3320,Z4828⟩⟩,⟨⟨⟨Z147,(R Z5237 u84 84),Z147,Z147⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6643 u40 40) u104 104),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2668,(R (R Z7590 u40 40) u104 104),Z2668,Z2668⟩,Z3666⟩,⟨⟨(R u65 Z449 65),Z5504,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6856 u40 40) u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2912,(R (R Z7802 u40 40) u104 104),Z2912,Z2912⟩,Z3849⟩,⟨⟨(R u79 Z747 79),(R (R Z5769 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2189,(R (R (R Z7018 u40 40) u70 70) u104 104),Z2189,Z2189⟩,(R u63 Z3128 63),(R (R Z4561 u42 42) u106 106)⟩,⟨⟨Z1129,(R Z6104 u82 82),Z1129,Z1129⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7255 u82 82) u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3395,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5117 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6272,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2533 113),(R Z7291 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R Z5270 u42 42) u84 84) u106 106),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1757,Z6735,Z1757,Z1757⟩,⟨(R u49 Z2701 49),(R (R Z7667 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3735⟩,⟨⟨(R u79 Z550 79),(R (R Z5655 u93 93) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1924,(R (R (R Z6902 u70 70) u82 82) u85 85),Z1924,Z1924⟩,(R (R Z2988 u26 26) u42 42),(R Z3982 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5800 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2300,(R Z7066 u118 118),Z2300,Z2300⟩,(R u127 Z3250 127),(R (R (R Z4670 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5154 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1389,Z6536,Z1389,Z1389⟩,⟨(R u113 Z2570 113),(R (R Z7363 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3582⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1799,(R Z6763 u82 82),Z1799,Z1799⟩,⟨(R Z2779 u22 22),(R (R Z7741 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3764⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z5722 u96 96),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z6964 u40 40) u70 70) u104 104),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u127 Z3056 127),(R Z4214 u84 84)⟩,⟨⟨Z941,(R (R Z5841 u42 42) u106 106),Z941,Z941⟩,⟨Z2358,(R (R Z7173 u82 82) u85 85),Z2358,Z2358⟩,(R u63 Z3268 63),(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5183 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z6604 u40 40) u104 104),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u113 Z2634 113),(R (R (R Z7446 u40 40) u85 85) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5461 u96 96),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1833,Z6819,Z1833,Z1833⟩,⟨(R u127 Z2850 127),(R Z7768 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3817⟩,⟨⟨(R u15 Z728 15),(R Z5747 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2096,(R (R Z6999 u70 70) u118 118),Z2096,Z2096⟩,Z3093,(R Z4522 u96 96)⟩,⟨⟨Z986,(R Z5871 u126 126),Z986,Z986⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7225 u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325,(R Z4849 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5241 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2672,(R (R Z7612 u40 40) u104 104),Z2672,Z2672⟩,Z3680⟩,⟨⟨Z459,(R Z5600 u96 96),Z459,Z459⟩,⟨Z1894,(R (R Z6866 u40 40) u104 104),Z1894,Z1894⟩,⟨(R u49 Z2927 49),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3862⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5773 u42 42) u106 106) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2215,(R (R Z7025 u70 70) u118 118),Z2215,Z2215⟩,(R u127 Z3164 127),(R (R Z4596 u42 42) u106 106)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6144 u40 40) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z7263 u82 82) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3413,(R (R Z4887 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5141 u42 42) u78 78) u96 96) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R (R Z6321 u40 40) u85 85) u104 104),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2541,(R (R (R Z7300 u40 40) u85 85) u104 104),Z2541,Z2541⟩,Z3517⟩,⟨⟨Z262,(R (R Z5276 u84 84) u126 126),Z262,Z262⟩,⟨(R Z1762 u106 106),Z6744,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2719 49),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3741⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5689 u42 42) u93 93) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1932,(R (R Z6909 u70 70) u82 82),Z1932,Z1932⟩,(R u90 Z2995 90),(R (R Z4022 u42 42) u106 106)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5805,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2329,(R (R Z7111 u40 40) u104 104),Z2329,Z2329⟩,(R u127 Z3254 127),Z4710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5159 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,(R (R Z6543 u40 40) u104 104),Z1394,Z1394⟩,⟨(R u49 Z2595 49),(R (R Z7380 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3591⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5297 u42 42) u84 84) u106 106) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1813,(R Z6774 u108 108),Z1813,Z1813⟩,⟨(R u63 Z2814 63),Z7747,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u15 Z622 15),(R Z5729 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1977,(R (R (R Z6975 u40 40) u70 70) u104 104),Z1977,Z1977⟩,(R u127 Z3063 127),(R Z4239 u84 84)⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5846 u42 42) u106 106) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2368,(R (R Z7183 u82 82) u108 108),Z2368,Z2368⟩,(R u63 Z3272 63),(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5190 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1471 u30 30),(R (R Z6632 u40 40) u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2647,(R (R (R Z7468 u40 40) u85 85) u104 104),Z2647,Z2647⟩,Z3642⟩,⟨⟨(R u1 Z415 1),Z5477,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1847,Z6826,Z1847,Z1847⟩,⟨Z2870,(R (R Z7779 u40 40) u104 104),Z2870,Z2870⟩,Z3828⟩,⟨⟨(R u15 Z735 15),(R (R Z5754 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2107 u42 42),(R (R Z7007 u70 70) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3115,(R Z4538 u96 96)⟩,⟨⟨(R Z993 u24 24),(R (R Z6002 u40 40) u104 104),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7234 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3352,(R Z4857 u96 96)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5254 u84 84) u93 93),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6656 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R (R (R Z7616 u40 40) u104 104) u118 118),Z2681,Z2681⟩,Z3697⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z5610 u42 42) u106 106),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1900,(R Z6874 u108 108),Z1900,Z1900⟩,⟨(R u113 Z2946 113),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩,⟨⟨(R u15 Z760 15),Z5784,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2238 u108 108),(R Z7035 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3194,Z4634⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z6172 u82 82),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2518 49),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3451,(R (R Z5060 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5066 u42 42) u78 78) u84 84) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1247,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1247,Z1247⟩,⟨(R u113 Z2526 113),(R (R Z7278 u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨(R Z190 u84 84),(R (R Z5263 u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1734 u42 42),(R (R Z6714 u70 70) u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2694,Z7649,Z2694,Z2694⟩,Z3706⟩,⟨⟨(R u15 Z525 15),Z5621,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1911,(R (R Z6884 u70 70) u82 82),Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩,⟨⟨(R u15 Z768 15),Z5790,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2250,(R Z7045 u82 82),Z2250,Z2250⟩,(R u63 Z3235 63),(R (R Z4657 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5146 u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1343,(R (R Z6424 u40 40) u104 104),Z1343,Z1343⟩,⟨(R u49 Z2546 49),Z7331,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3542⟩,⟨⟨(R u15 Z302 15),(R Z5282 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1783,(R Z6751 u82 82),Z1783,Z1783⟩,⟨Z2761,(R Z7683 u118 118),Z2761,Z2761⟩,Z3756⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1943,(R (R Z6916 u70 70) u82 82),Z1943,Z1943⟩,(R u63 Z3025 63),(R Z4138 u78 78)⟩,⟨⟨Z917,(R (R Z5819 u42 42) u106 106),Z917,Z917⟩,⟨Z2345,(R (R Z7145 u40 40) u104 104),Z2345,Z2345⟩,(R u127 Z3260 127),(R (R Z4757 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5172 u42 42) u78 78) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z6575 u40 40) u104 104),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u49 Z2610 49),(R Z7397 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨Z364,(R Z5308 u84 84),Z364,Z364⟩,⟨Z1820,(R (R (R Z6786 u40 40) u85 85) u104 104),Z1820,Z1820⟩,⟨(R u127 Z2834 127),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3799⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z2024 u104 104),(R Z6981 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3081,(R (R Z4442 u42 42) u106 106)⟩,⟨⟨Z973,(R (R (R Z5851 u42 42) u106 106) u126 126),Z973,Z973⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R u127 Z3298 127),(R (R Z4783 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6639 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R (R (R Z7473 u40 40) u85 85) u104 104),Z2665,Z2665⟩,Z3656⟩,⟨⟨(R u65 Z441 65),(R (R Z5491 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6846 u118 118),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u88 Z2892 88),(R (R Z7799 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3842⟩,⟨⟨(R u79 Z744 79),(R Z5760 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2133 u106 106),(R Z7015 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3123 u108 108),(R Z4547 u96 96)⟩,⟨⟨(R Z1045 u22 22),(R (R (R Z6074 u40 40) u70 70) u104 104),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2478 u40 40),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3378,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5071 u78 78) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z1265 90),Z6260,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2530 113),(R (R Z7286 u82 82) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5267 u84 84) u96 96) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1750,(R (R Z6726 u70 70) u108 108),Z1750,Z1750⟩,⟨(R Z2698 u84 84),(R Z7655 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3730⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5634 u42 42) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1920,(R (R Z6896 u70 70) u108 108),Z1920,Z1920⟩,⟨Z2976,(R (R (R Z7832 u40 40) u104 104) u118 118),Z2976,Z2976⟩,Z3886⟩,⟨⟨Z811,(R (R Z5797 u42 42) u106 106),Z811,Z811⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z7051 u82 82) u118 118),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R u63 Z3247 63),(R (R Z4663 u42 42) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5150 u42 42) u78 78) u106 106),Z35,Z35⟩,⟨Z1369,(R (R Z6466 u40 40) u104 104),Z1369,Z1369⟩,⟨(R u49 Z2550 49),(R Z7341 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3561⟩,⟨⟨(R u15 Z317 15),(R Z5288 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1796,(R (R Z6759 u82 82) u108 108),Z1796,Z1796⟩,⟨(R Z2776 u22 22),(R (R Z7734 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3761⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5717 u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1955,(R (R (R Z6925 u40 40) u70 70) u104 104),Z1955,Z1955⟩,(R u127 Z3049 127),(R (R (R Z4162 u42 42) u78 78) u106 106)⟩,⟨⟨Z926,(R (R Z5838 u42 42) u106 106),Z926,Z926⟩,⟨Z2351,(R (R Z7155 u40 40) u104 104),Z2351,Z2351⟩,(R u63 Z3265 63),(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5176 u42 42) u78 78) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1420 u12 12) u26 26),Z6600,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2624 113),(R (R Z7429 u85 85) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3620⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5436 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1827,(R (R Z6811 u40 40) u104 104),Z1827,Z1827⟩,⟨(R u127 Z2846 127),(R Z7760 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨(R Z692 u30 30),(R Z5739 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2029,(R Z6995 u70 70),Z2029,Z2029⟩,Z3088,(R Z4466 u126 126)⟩,⟨⟨Z980,Z5864,Z980,Z980⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z7220 u40 40) u82 82) u104 104),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3321,Z4829⟩⟩,⟨⟨⟨Z153,(R Z5238 u84 84),Z153,Z153⟩,⟨(R Z1629 u30 30),(R (R Z6644 u40 40) u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2669,(R Z7595 u118 118),Z2669,Z2669⟩,Z3668⟩,⟨⟨(R u65 Z450 65),(R (R Z5587 u93 93) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1871,(R (R Z6863 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u49 Z2914 49),(R Z7806 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3854⟩,⟨⟨(R u79 Z748 79),(R (R Z5770 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2191,(R (R (R Z7019 u40 40) u70 70) u104 104),Z2191,Z2191⟩,(R u63 Z3137 63),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨Z1141,Z6140,Z1141,Z1141⟩,⟨(R Z2504 u104 104),(R Z7256 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3397,(R (R Z4883 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5138 u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z6276 u108 108),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2534 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩,⟨⟨Z249,(R Z5271 u84 84),Z249,Z249⟩,⟨(R Z1759 u106 106),Z6736,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2705 49),(R (R (R Z7668 u40 40) u104 104) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3737⟩,⟨⟨(R u79 Z551 79),(R (R Z5660 u93 93) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1929,(R (R Z6904 u70 70) u82 82),Z1929,Z1929⟩,(R (R Z2989 u26 26) u42 42),Z3998⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5801 u42 42) u106 106) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2318,Z7067,Z2318,Z2318⟩,(R u127 Z3251 127),Z4678⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5155 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,Z6540,Z1390,Z1390⟩,⟨(R u113 Z2575 113),(R (R Z7377 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3585⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1800,(R Z6764 u85 85),Z1800,Z1800⟩,⟨Z2806,Z7742,Z2806,Z2806⟩,Z3765⟩,⟨⟨Z618,(R Z5723 u96 96),Z618,Z618⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6968 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u127 Z3057 127),(R Z4222 u84 84)⟩,⟨⟨Z960,(R (R (R Z5842 u42 42) u106 106) u126 126),Z960,Z960⟩,⟨Z2362,(R Z7176 u82 82),Z2362,Z2362⟩,(R u63 Z3269 63),(R (R Z4773 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5185 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1464,Z6616,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z7450 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩,⟨⟨Z406,(R (R Z5463 u96 96) u126 126),Z406,Z406⟩,⟨Z1834,(R (R Z6822 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u127 Z2852 127),(R Z7774 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩,⟨⟨(R u15 Z730 15),(R Z5748 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2102,(R Z7000 u70 70),Z2102,Z2102⟩,Z3096,(R (R (R Z4525 u42 42) u96 96) u106 106)⟩,⟨⟨Z990,(R Z5872 u126 126),Z990,Z990⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7228 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3326,(R Z4850 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5243 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2673,(R (R (R Z7613 u40 40) u104 104) u108 108),Z2673,Z2673⟩,Z3684⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z5601 u42 42) u96 96) u106 106),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1896,(R (R (R Z6867 u40 40) u104 104) u118 118),Z1896,Z1896⟩,⟨(R u49 Z2932 49),(R (R Z7819 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩,⟨⟨(R u79 Z754 79),Z5779,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2229,(R (R Z7028 u70 70) u108 108),Z2229,Z2229⟩,(R (R Z3175 u93 93) u126 126),Z4606⟩,⟨⟨(R u88 Z1161 88),Z6148,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2511 49),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417,(R Z4893 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5142 u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1330 90),(R (R (R Z6322 u40 40) u85 85) u104 104),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2542 49),(R (R Z7302 u85 85) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3522⟩,⟨⟨(R Z268 u22 22),(R Z5277 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1763 u106 106),(R Z6746 u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2738 113),(R (R Z7672 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3742⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5690 u42 42) u93 93) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1933,(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),Z1933,Z1933⟩,(R u90 Z3006 90),Z4026⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5811,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2330,Z7128,Z2330,Z2330⟩,(R u127 Z3255 127),Z4714⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5161 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1399,(R (R Z6544 u40 40) u104 104),Z1399,Z1399⟩,⟨(R u49 Z2596 49),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3595⟩,⟨⟨(R u79 Z344 79),(R Z5299 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1814,Z6776,Z1814,Z1814⟩,⟨(R u63 Z2815 63),(R (R Z7748 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R u15 Z630 15),(R Z5730 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1999 u40 40),(R (R Z6977 u70 70) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3068,(R Z4242 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5847 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2369 u42 42),(R (R Z7186 u82 82) u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3273 63),(R (R (R Z4777 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5192 u78 78) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2653,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),Z2653,Z2653⟩,Z3644⟩,⟨⟨(R u1 Z426 1),(R (R Z5481 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1848,(R Z6827 u118 118),Z1848,Z1848⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7780 u40 40) u104 104) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u15 Z739 15),Z5755,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2108 u42 42),(R (R (R Z7009 u40 40) u70 70) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3118 u108 108),(R Z4541 u96 96)⟩,⟨⟨(R Z995 u24 24),(R (R Z6004 u40 40) u104 104),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7235 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357,(R (R Z4858 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5258 u84 84) u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6672,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,(R (R Z7617 u40 40) u104 104),Z2684,Z2684⟩,Z3699⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5613,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1901,(R Z6875 u108 108),Z1901,Z1901⟩,⟨(R u113 Z2947 113),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩,⟨⟨(R u15 Z761 15),(R Z5785 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2240 u108 108),(R (R Z7036 u70 70) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3199 u30 30),Z4638⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6200 u82 82),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2521 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3452,(R (R (R Z5062 u78 78) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5067 u78 78) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1248,(R Z6218 u82 82),Z1248,Z1248⟩,⟨(R u113 Z2527 113),(R (R Z7283 u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨Z194,(R (R Z5264 u84 84) u96 96),Z194,Z194⟩,⟨Z1735,(R Z6719 u70 70),Z1735,Z1735⟩,⟨(R Z2695 u84 84),(R Z7650 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3719⟩,⟨⟨(R u15 Z529 15),Z5622,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1912,(R Z6885 u70 70),Z1912,Z1912⟩,⟨(R u113 Z2958 113),(R (R Z7829 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5792,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2259,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2259,Z2259⟩,(R u63 Z3238 63),(R (R Z4658 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5147 u78 78) u96 96) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1350,Z6428,Z1350,Z1350⟩,⟨(R u49 Z2547 49),Z7333,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3543⟩,⟨⟨(R u15 Z305 15),(R Z5283 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1786,(R Z6752 u82 82),Z1786,Z1786⟩,⟨Z2764,(R Z7685 u118 118),Z2764,Z2764⟩,Z3758⟩,⟨⟨(R u76 Z608 76),(R Z5713 u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1944,(R Z6919 u70 70),Z1944,Z1944⟩,(R u63 Z3036 63),(R (R Z4145 u78 78) u96 96)⟩,⟨⟨Z922,(R (R Z5820 u42 42) u106 106),Z922,Z922⟩,⟨Z2347,(R (R Z7152 u40 40) u104 104),Z2347,Z2347⟩,(R u127 Z3261 127),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5173 u42 42) u78 78) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1416 u26 26),(R (R Z6576 u40 40) u104 104),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2621 113),(R (R (R Z7416 u40 40) u85 85) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3617⟩,⟨⟨(R Z375 u40 40),(R (R Z5309 u84 84) u126 126),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1821,(R (R Z6788 u85 85) u108 108),Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R (R Z7753 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3800⟩,⟨⟨Z676,(R (R (R Z5735 u42 42) u96 96) u106 106),Z676,Z676⟩,⟨(R Z2025 u104 104),(R Z6992 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3085,Z4454⟩,⟨⟨Z974,(R (R (R Z5852 u42 42) u106 106) u126 126),Z974,Z974⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z7197 u82 82) u85 85) u108 108),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3317,(R (R Z4806 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5235 u84 84) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6640 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2666,(R (R Z7571 u40 40) u104 104),Z2666,Z2666⟩,Z3661⟩,⟨⟨(R u65 Z446 65),(R (R Z5492 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1868 u108 108),(R (R Z6849 u40 40) u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u88 Z2903 88),(R (R Z7800 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3847⟩,⟨⟨(R u79 Z745 79),Z5766,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2134 u106 106),(R (R (R Z7016 u40 40) u70 70) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3124,(R (R Z4550 u96 96) u126 126)⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z6075 u40 40) u70 70) u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2479 u40 40),(R (R Z7252 u82 82) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3380,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5072 u78 78) u84 84) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1287 u93 93),(R (R Z6266 u40 40) u104 104),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2531 113),(R Z7287 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨(R u65 Z233 65),(R Z5268 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1751,(R Z6728 u70 70),Z1751,Z1751⟩,⟨(R Z2699 u84 84),(R (R Z7660 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3732⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5636 u42 42) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1922,(R Z6898 u70 70),Z1922,Z1922⟩,⟨(R Z2986 u42 42),(R (R Z7844 u108 108) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z3931 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5798 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7053 u85 85),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,(R u127 Z3248 127),(R (R Z4666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5152 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1376,(R (R Z6468 u40 40) u104 104),Z1376,Z1376⟩,⟨(R u49 Z2551 49),(R (R Z7355 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨(R u15 Z320 15),(R (R Z5291 u84 84) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1797,(R Z6761 u82 82),Z1797,Z1797⟩,⟨(R Z2777 u22 22),(R Z7736 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3762⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z5718 u42 42) u96 96) u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6931 u70 70),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u127 Z3050 127),(R Z4174 u78 78)⟩,⟨⟨Z937,(R (R Z5839 u42 42) u106 106),Z937,Z937⟩,⟨Z2352,(R (R (R Z7156 u40 40) u104 104) u118 118),Z2352,Z2352⟩,(R u63 Z3266 63),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5177 u42 42) u78 78) u106 106) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z6602 u40 40) u104 104),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u113 Z2632 113),(R Z7430 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5447 u42 42) u93 93) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1828,Z6812,Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R Z7764 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3814⟩,⟨⟨(R Z694 u30 30),(R Z5741 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2083,(R Z6997 u70 70),Z2083,Z2083⟩,Z3091,(R (R (R Z4486 u42 42) u93 93) u106 106)⟩,⟨⟨Z984,(R Z5868 u126 126),Z984,Z984⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7222 u82 82) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3323,Z4836⟩⟩,⟨⟨⟨Z160,(R Z5239 u84 84),Z160,Z160⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z6645 u40 40) u104 104) u118 118),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2670,(R (R Z7598 u40 40) u104 104),Z2670,Z2670⟩,Z3670⟩,⟨⟨(R u65 Z452 65),(R Z5598 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1873,(R (R (R Z6864 u40 40) u104 104) u108 108),Z1873,Z1873⟩,⟨(R u49 Z2920 49),(R Z7813 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3860⟩,⟨⟨(R u79 Z751 79),(R (R Z5771 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2193,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),Z2193,Z2193⟩,(R u63 Z3140 63),Z4590⟩,⟨⟨Z1142,(R (R Z6142 u40 40) u104 104),Z1142,Z1142⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7257 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3399,(R (R Z4885 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5139 u78 78) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1324 90),Z6291,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2536 113),(R Z7295 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3500⟩,⟨⟨Z256,(R Z5273 u84 84),Z256,Z256⟩,⟨(R Z1760 u106 106),Z6738,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2706 49),(R (R Z7669 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3738⟩,⟨⟨(R u79 Z555 79),(R Z5663 u93 93),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1930,(R (R Z6905 u70 70) u82 82),Z1930,Z1930⟩,(R (R Z2990 u26 26) u42 42),(R Z4006 u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5803,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2319,(R (R (R Z7075 u40 40) u85 85) u104 104),Z2319,Z2319⟩,(R u127 Z3252 127),Z4686⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5156 u78 78) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,(R (R Z6541 u40 40) u104 104),Z1392,Z1392⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z7378 u40 40) u104 104) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3586⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1808,Z6767,Z1808,Z1808⟩,⟨(R u63 Z2808 63),Z7744,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3767⟩,⟨⟨(R u15 Z620 15),(R (R Z5724 u96 96) u126 126),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6972 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R u127 Z3061 127),(R (R (R Z4226 u42 42) u84 84) u106 106)⟩,⟨⟨Z961,(R (R Z5843 u42 42) u106 106),Z961,Z961⟩,⟨Z2363,(R Z7178 u82 82),Z2363,Z2363⟩,(R u63 Z3270 63),(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5186 u78 78) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1465,Z6628,Z1465,Z1465⟩,⟨(R u113 Z2636 113),(R (R Z7451 u85 85) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨(R u1 Z408 1),(R (R Z5466 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1838,(R Z6824 u108 108),Z1838,Z1838⟩,⟨Z2859,(R (R (R Z7777 u40 40) u104 104) u108 108),Z2859,Z2859⟩,Z3826⟩,⟨⟨(R u15 Z731 15),(R Z5750 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2104 u42 42),(R Z7001 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3099,(R (R (R Z4526 u42 42) u96 96) u106 106)⟩,⟨⟨(R Z991 u24 24),Z5968,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3327,(R (R (R Z4852 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5248 u84 84) u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6651 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R (R Z7614 u40 40) u104 104),Z2678,Z2678⟩,Z3686⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5604 u96 96),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1897,(R (R Z6868 u40 40) u104 104),Z1897,Z1897⟩,⟨(R u113 Z2940 113),(R (R Z7820 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨(R u79 Z757 79),Z5780,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2231,(R (R Z7030 u70 70) u108 108),Z2231,Z2231⟩,Z3182,Z4610⟩,⟨⟨(R u88 Z1162 88),Z6156,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2514 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3418,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5143 u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R (R Z6323 u40 40) u85 85) u104 104),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2543 49),(R Z7304 u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3524⟩,⟨⟨(R Z270 u22 22),(R (R (R Z5278 u42 42) u84 84) u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1765,Z6747,Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z7679 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3743⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5691 u42 42) u93 93) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1934,(R (R (R Z6912 u70 70) u82 82) u108 108),Z1934,Z1934⟩,(R (R Z3012 u106 106) u126 126),Z4034⟩,⟨⟨(R Z887 u22 22),Z5812,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2339,(R (R Z7130 u40 40) u104 104),Z2339,Z2339⟩,(R u127 Z3257 127),Z4722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5165 u42 42) u78 78) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1401,Z6548,Z1401,Z1401⟩,⟨(R u49 Z2597 49),(R (R Z7382 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨(R u79 Z346 79),(R Z5301 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1815,(R Z6777 u118 118),Z1815,Z1815⟩,⟨(R u63 Z2823 63),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3793⟩,⟨⟨(R u15 Z634 15),(R (R Z5731 u96 96) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2001 u40 40),(R Z6978 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3071,(R (R Z4342 u42 42) u106 106)⟩,⟨⟨(R Z967 u84 84),(R (R Z5848 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2370 u42 42),(R Z7187 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3274 63),(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5209 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,(R (R (R Z7470 u40 40) u85 85) u104 104),Z2656,Z2656⟩,Z3645⟩,⟨⟨(R u65 Z434 65),Z5484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1854,(R (R Z6841 u40 40) u104 104),Z1854,Z1854⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7781 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R u15 Z741 15),Z5757,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2122,(R Z7010 u70 70),Z2122,Z2122⟩,(R Z3120 u108 108),(R Z4542 u96 96)⟩,⟨⟨(R Z996 u24 24),Z6028,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2454,(R (R Z7236 u82 82) u118 118),Z2454,Z2454⟩,Z3359,Z4866⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5259 u84 84) u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6688 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2685,Z7644,Z2685,Z2685⟩,Z3701⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z5615,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1905,(R (R Z6876 u108 108) u118 118),Z1905,Z1905⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩,⟨⟨(R u15 Z762 15),Z5786,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2241,(R Z7037 u82 82),Z2241,Z2241⟩,(R Z3200 u30 30),Z4642⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2522 49),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3455,(R (R Z5063 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5069 u78 78) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1254,(R Z6232 u82 82),Z1254,Z1254⟩,⟨(R u113 Z2528 113),(R (R Z7284 u82 82) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R u1 Z200 1),(R (R Z5265 u84 84) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1736 u42 42),(R Z6721 u70 70),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2696 u84 84),Z7651,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3725⟩,⟨⟨(R u15 Z531 15),Z5623,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1918,(R Z6891 u70 70),Z1918,Z1918⟩,⟨Z2965,(R (R (R Z7830 u40 40) u104 104) u118 118),Z2965,Z2965⟩,Z3881⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5794,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z7048 u82 82) u108 108),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,(R u63 Z3241 63),(R (R Z4659 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5148 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1364,Z6458,Z1364,Z1364⟩,⟨(R u49 Z2548 49),(R (R Z7336 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3553⟩,⟨⟨(R u15 Z308 15),(R (R Z5284 u84 84) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1788,(R Z6754 u82 82),Z1788,Z1788⟩,⟨Z2767,(R Z7687 u118 118),Z2767,Z2767⟩,Z3759⟩,⟨⟨(R u76 Z612 76),(R Z5714 u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1948 u40 40),(R Z6920 u70 70),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u63 Z3037 63),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z924,Z5832,Z924,Z924⟩,⟨Z2348,(R (R (R Z7153 u40 40) u104 104) u108 108),Z2348,Z2348⟩,(R u127 Z3263 127),(R Z4762 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5174 u42 42) u78 78) u106 106),Z88,Z88⟩,⟨(R (R Z1417 u12 12) u26 26),Z6580,(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨(R u113 Z2622 113),(R Z7424 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3618⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5311 u84 84) u126 126),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1822,(R Z6790 u85 85),Z1822,Z1822⟩,⟨(R u127 Z2840 127),Z7756,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩,⟨⟨Z682,(R (R (R Z5736 u42 42) u96 96) u106 106),Z682,Z682⟩,⟨(R Z2027 u104 104),(R Z6993 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3086,Z4458⟩,⟨⟨Z978,Z5857,Z978,Z978⟩,⟨(R (R Z2398 u78 78) u126 126),(R (R Z7199 u82 82) u85 85),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3318,(R Z4827 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5236 u84 84) u96 96),Z141,Z141⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6642 u40 40) u104 104),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2667,Z7588,Z2667,Z2667⟩,Z3665⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5493 u42 42) u106 106) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6851 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7801 u40 40) u104 104) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3848⟩,⟨⟨(R u79 Z746 79),(R (R Z5768 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2135,(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),Z2135,Z2135⟩,(R u63 Z3127 63),Z4554⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z6076 u40 40) u70 70) u104 104),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7254 u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3392,(R (R Z4876 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5095 u42 42) u78 78) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z6268 u40 40) u104 104),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2532 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨(R u65 Z238 65),(R Z5269 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1754,(R Z6731 u82 82),Z1754,Z1754⟩,⟨Z2700,(R Z7665 u118 118),Z2700,Z2700⟩,Z3733⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5648,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1923,(R (R Z6901 u70 70) u82 82),Z1923,Z1923⟩,⟨(R Z2987 u26 26),(R Z7852 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z3947 u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5799 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2295,(R (R Z7061 u40 40) u104 104),Z2295,Z2295⟩,(R u127 Z3249 127),(R (R Z4667 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5153 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,Z6492,Z1388,Z1388⟩,⟨(R u113 Z2569 113),(R Z7360 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3581⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1798,(R (R Z6762 u82 82) u118 118),Z1798,Z1798⟩,⟨(R Z2778 u22 22),(R Z7739 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3763⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5721 u96 96),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u127 Z3051 127),(R (R Z4210 u84 84) u96 96)⟩,⟨⟨Z940,(R (R Z5840 u42 42) u106 106),Z940,Z940⟩,⟨Z2357,(R (R Z7157 u40 40) u104 104),Z2357,Z2357⟩,(R u63 Z3267 63),(R (R Z4767 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5179 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u76 Z1430 76),(R (R Z6603 u40 40) u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2633 113),(R Z7431 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩,⟨⟨(R u88 Z385 88),(R (R (R Z5457 u42 42) u96 96) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1832,Z6814,Z1832,Z1832⟩,⟨(R u127 Z2849 127),(R Z7766 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3816⟩,⟨⟨(R Z695 u30 30),(R (R Z5746 u96 96) u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2095,(R Z6998 u70 70),Z2095,Z2095⟩,Z3092,(R Z4518 u96 96)⟩,⟨⟨Z985,Z5869,Z985,Z985⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7224 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324,(R (R Z4838 u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5240 u42 42) u84 84) u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2671,(R (R Z7605 u40 40) u104 104),Z2671,Z2671⟩,Z3672⟩,⟨⟨Z455,(R Z5599 u96 96),Z455,Z455⟩,⟨Z1893,(R (R Z6865 u40 40) u104 104),Z1893,Z1893⟩,⟨(R u49 Z2921 49),(R Z7817 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩,⟨⟨(R u79 Z752 79),(R (R Z5772 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2214,(R (R (R Z7021 u40 40) u70 70) u104 104),Z2214,Z2214⟩,(R u127 Z3162 127),(R (R Z4594 u42 42) u106 106)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6143 u40 40) u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2509 49),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412,(R (R Z4886 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5140 u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6292,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2540 113),(R Z7297 u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3510⟩,⟨⟨Z258,(R Z5275 u84 84),Z258,Z258⟩,⟨Z1761,(R (R Z6741 u40 40) u104 104),Z1761,Z1761⟩,⟨(R u49 Z2707 49),(R (R Z7670 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5673 u42 42) u93 93) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1931,(R (R Z6907 u70 70) u82 82),Z1931,Z1931⟩,(R (R Z2991 u26 26) u42 42),Z4014⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5804,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2326,(R (R Z7100 u40 40) u104 104),Z2326,Z2326⟩,(R u127 Z3253 127),Z4703⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5158 u42 42) u78 78) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,(R (R Z6542 u40 40) u104 104),Z1393,Z1393⟩,⟨Z2594,(R (R Z7379 u40 40) u104 104),Z2594,Z2594⟩,Z3589⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1812,(R (R Z6772 u40 40) u104 104),Z1812,Z1812⟩,⟨(R u63 Z2811 63),(R Z7746 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3771⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6974 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u127 Z3062 127),(R Z4238 u84 84)⟩,⟨⟨(R Z964 u84 84),(R (R Z5845 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2364,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2364,Z2364⟩,(R u63 Z3271 63),(R Z4775 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5188 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1470 u30 30),(R (R Z6631 u40 40) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2645,(R (R (R Z7461 u40 40) u85 85) u104 104),Z2645,Z2645⟩,Z3641⟩,⟨⟨(R u1 Z414 1),(R (R Z5474 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1843 u40 40),Z6825,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2860,(R (R Z7778 u40 40) u104 104),Z2860,Z2860⟩,Z3827⟩,⟨⟨(R u15 Z732 15),(R (R Z5751 u96 96) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2105 u42 42),(R (R (R Z7002 u40 40) u70 70) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3108,(R (R (R Z4527 u42 42) u96 96) u106 106)⟩,⟨⟨(R Z992 u24 24),Z5996,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7233 u82 82) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3351,(R Z4855 u96 96)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5249 u84 84) u93 93),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6652 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2679,(R (R Z7615 u40 40) u104 104),Z2679,Z2679⟩,Z3688⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R (R Z5607 u96 96) u126 126),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1899,(R Z6869 u108 108),Z1899,Z1899⟩,⟨(R u113 Z2943 113),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨Z758,Z5783,Z758,Z758⟩,⟨(R Z2237 u108 108),(R (R Z7032 u70 70) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3188,(R (R Z4622 u42 42) u106 106)⟩,⟨⟨(R Z1181 u85 85),(R Z6164 u118 118),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u49 Z2515 49),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3420,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5144 u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2544 49),(R Z7306 u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3525⟩,⟨⟨(R Z272 u22 22),(R Z5279 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1770,(R Z6748 u82 82),Z1770,Z1770⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7680 u108 108) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3745⟩,⟨⟨(R u76 Z602 76),(R Z5708 u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1941,(R (R Z6914 u70 70) u82 82),Z1941,Z1941⟩,Z3018,Z4038⟩,⟨⟨(R Z888 u26 26),Z5814,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2342,(R Z7135 u118 118),Z2342,Z2342⟩,(R u127 Z3258 127),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5167 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1403,(R Z6552 u108 108),Z1403,Z1403⟩,⟨(R u49 Z2598 49),(R Z7389 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩,⟨⟨Z353,(R (R Z5302 u84 84) u126 126),Z353,Z353⟩,⟨Z1817,(R Z6781 u85 85),Z1817,Z1817⟩,⟨(R u63 Z2824 63),(R (R Z7750 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3794⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2002 u40 40),(R Z6979 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3079,(R Z4422 u93 93)⟩,⟨⟨Z969,(R (R (R Z5849 u42 42) u106 106) u126 126),Z969,Z969⟩,⟨Z2376,(R (R Z7189 u82 82) u85 85),Z2376,Z2376⟩,(R u127 Z3295 127),(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5211 u84 84) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2660,(R (R (R Z7471 u40 40) u85 85) u104 104),Z2660,Z2660⟩,Z3647⟩,⟨⟨(R u65 Z437 65),(R (R Z5488 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1860,(R Z6843 u108 108),Z1860,Z1860⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7788 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3831⟩,⟨⟨(R u79 Z742 79),Z5758,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2130 u106 106),(R Z7012 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3121 u108 108),(R Z4543 u96 96)⟩,⟨⟨Z1037,(R Z6040 u70 70),Z1037,Z1037⟩,⟨(R Z2475 u40 40),(R Z7237 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3372,(R (R Z4869 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5260 u84 84) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1712,Z6690,Z1712,Z1712⟩,⟨Z2687,(R (R Z7645 u40 40) u104 104),Z2687,Z2687⟩,Z3703⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5617,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1906,(R Z6877 u108 108),Z1906,Z1906⟩,⟨(R u113 Z2953 113),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3876⟩,⟨⟨(R u15 Z766 15),(R Z5788 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2247,(R (R Z7038 u82 82) u85 85),Z2247,Z2247⟩,(R Z3201 u30 30),(R (R Z4650 u42 42) u106 106)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456,(R (R Z5064 u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21161 ok21161)
