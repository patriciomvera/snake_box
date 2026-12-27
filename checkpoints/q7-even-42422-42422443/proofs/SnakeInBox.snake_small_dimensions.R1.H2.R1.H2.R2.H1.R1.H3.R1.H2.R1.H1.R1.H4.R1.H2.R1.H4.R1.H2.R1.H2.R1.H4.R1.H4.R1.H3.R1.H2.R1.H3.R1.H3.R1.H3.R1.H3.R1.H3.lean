import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s33699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 97867541135396) (lf 57349)) (node (lf 270351) (lf 138546787147840) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 918834387058524214) (lf 113812943986823) (lf 113812943986823)) (node (lf 893029) (lf 12616982588) (lf 893029) (lf 893029))) (node (node (lf 40133852274697) (lf 3195211) (lf 8707836071577133973542) (lf 40133852274697)) (node (lf 1515685) (lf 1134990677302771728) (lf 1515685) (lf 1515685)) (node (lf 59928551710733) (lf 9150503904843137646664) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 6567707497755597504520) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5570256915) (lf 3195253) (lf 115461069619256) (lf 5570256915)) (node (lf 3422855189) (lf 9150404799263056248856) (lf 3422855189) (lf 3422855189)) (node (lf 9076798001593970114710) (lf 1004384089891045384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8560280116893024223240) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307817394325) (lf 1116982327987077144) (lf 8707908148962381332554) (lf 119307817394325)) (node (lf 9224227824150620029098) (lf 981870486714056732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441746460) (lf 1004403882979688484) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1007735) (lf 8707908114877520871436) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204363) (lf 3309861) (lf 7969840206738331500580) (lf 1204363)) (node (lf 1237135) (lf 1135019267223158860) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 109963645616186) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1044942878508122180) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885902347) (lf 3424599) (lf 127554758180906) (lf 2885902347)) (node (lf 15772115115) (lf 12482723856) (lf 15772115115) (lf 15772115115)) (node (lf 1062962225558880396) (lf 1117002666804641864) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 8707601867903835865096) (lf 1957999) (lf 1957999))) (node (node (lf 1677893637) (lf 3506559) (lf 111063291478076) (lf 1677893637)) (node (lf 30239992635415) (lf 109961363914776) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509769) (lf 9127583752) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 6936714439023520940044) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959660571) (lf 1008895937198424092) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 10469900316) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232406172) (lf 1044940127917113380) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2023647) (lf 7453250299084138692628) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3522863) (lf 8707773020082839044132) (lf 4630814725)) (node (lf 10805813401) (lf 917571) (lf 10805813401) (lf 10805813401)) (node (lf 1044953874296258756) (lf 963880277192015936) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642341) (lf 14497079384) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143965709) (lf 3440993) (lf 8560172053591711318066) (lf 42333143965709)) (node (lf 1941645) (lf 14630469648) (lf 1941645) (lf 1941645)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 7305739390291907379208) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5838659603) (lf 89620666875920) (lf 111063828348996) (lf 5838659603)) (node (lf 1515577) (lf 136349643374616) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 860290892316508172) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 6936804511016068513804) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 837769597188259894) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 112155286831150) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 1004413778987139114) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050873) (lf 7748515297854340235284) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 6936777503711955402790) (lf 4765048839)) (node (lf 1876133) (lf 123156241973344) (lf 1876133) (lf 1876133)) (node (lf 113813212455051) (lf 16643981376) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 1062977068226936936) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3342697) (lf 8117414170323392626744) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 702645112269930520) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106587207) (lf 138553498501216) (lf 48934106587207) (lf 48934106587207)) (node (lf 991333) (lf 108860778528776) (lf 991333) (lf 991333))) (node (node (lf 48932092846101) (lf 13087146000) (lf 118760544075846) (lf 48932092846101)) (node (lf 1531963) (lf 819740898383806492) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1004400583371014164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 8707745985290935238668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 13087752250) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342661) (lf 16912449582) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 14966734898) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 6789149506826970382372) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 8707664933691781955620) (lf 155655)) (node (lf 188431) (lf 1008916280780783688) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 12214730806) (lf 118211393151111) (lf 118211393151111)) (node (lf 827429) (lf 1004421476776607804) (lf 827429) (lf 827429))) (node (node (lf 10268778631) (lf 3342667) (lf 7969795174040592597034) (lf 10268778631)) (node (lf 15637880997) (lf 10469212176) (lf 15637880997) (lf 15637880997)) (node (lf 59929625468941) (lf 119860189937736) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 81372987424776) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12013707411) (lf 3424633) (lf 129754720993336) (lf 12013707411)) (node (lf 4094107669) (lf 9150422813661565763608) (lf 4094107669) (lf 4094107669)) (node (lf 53332287348761) (lf 860280996443275272) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147497) (lf 6567707499954620760076) (lf 8121147497) (lf 8121147497))) (node (node (lf 101715631349897) (lf 819744752848519196) (lf 127557845188696) (lf 101715631349897)) (node (lf 1548349) (lf 1134992876326354972) (lf 1548349) (lf 1548349)) (node (lf 139103053766861) (lf 1004410480049553444) (lf 139103053766861) (lf 139103053766861)) (node (lf 909407) (lf 6789140490831622602772) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3227943) (lf 107763145932836) (lf 1597587)) (node (lf 8191210140627507527822) (lf 113262784806990) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 9298086856935755857978) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 14966898758) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3277145) (lf 101167015591986) (lf 13624254603)) (node (lf 1548459) (lf 109955995140112) (lf 1548459) (lf 1548459)) (node (lf 1695823) (lf 9298086866831360507980) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 8560054936911655288840) (lf 7584210991) (lf 7584210991))) (node (node (lf 702645114753925252) (lf 107214597963811) (lf 115461338054716) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 9298059816646293913624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441666201) (lf 1004421473286946824) (lf 119311441666201) (lf 119311441666201)) (node (lf 1121531562716496056) (lf 8117306059743079727116) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6107389979) (lf 1116982328255512604) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 1008892085954936860) (lf 532543) (lf 532543)) (node (lf 778327) (lf 1004410480183771174) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 6936777493816350752788) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 127554355527716) (lf 13221568645)) (node (lf 1335331) (lf 16912769148) (lf 1335331) (lf 1335331)) (node (lf 1044953874296258696) (lf 1135017065582231616) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13282160193960349040712) (lf 14967079004) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10537246859) (lf 3539297) (lf 111062620389426) (lf 10537246859)) (node (lf 1062952877562298508) (lf 16912449552) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12470512451469747699730) (lf 9298276019115222040654) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896947) (lf 7231970428395444469768) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282175639) (lf 102265520603152) (lf 8707773037675025088580) (lf 12282175639)) (node (lf 35737953558553) (lf 9150548914451132366872) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 909832137485139980) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 7231970430594467725324) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 12215148598) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 918844280247222318) (lf 680003) (lf 680003)) (node (lf 1013431976714764448) (lf 1004418177033715754) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 108861583835156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 6936804525309719674918) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 1135030264486920288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461643) (lf 1135024762163740736) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 6789032397843495747592) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3260781) (lf 107764488110136) (lf 9346855575561)) (node (lf 837769598262853778) (lf 900803493190025240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 1008923971792142422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 8707754990291166740488) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054252200188107210772) (lf 83567178965016) (lf 7969939304621831503942) (lf 84628054252200188107210772)) (node (lf 94902964506261946789871642) (lf 837755296893321244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 12819005460) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 7969903243938975268876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719763613) (lf 109955995140131) (lf 121508719763613) (lf 121508719763613)) (node (lf 918844288368394372) (lf 9297996782744185028662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 1062972119552196658) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 7453313358275015016484) (lf 1106053)) (node (lf 1319063) (lf 927853684363739212) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 1116992771199991862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1004411581708681284) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 3490127) (lf 101166478721066) (lf 110511187370117)) (node (lf 1908873) (lf 1134992876326060048) (lf 1908873) (lf 1908873)) (node (lf 130306960629963) (lf 138551887888456) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 6789140484234552836104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013756563) (lf 3187075) (lf 107764756545596) (lf 12013756563)) (node (lf 466965) (lf 10201071640) (lf 466965) (lf 466965)) (node (lf 66526963769417) (lf 860290892048072712) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121032761) (lf 81373255860236) (lf 8121032761) (lf 8121032761))) (node (node (lf 6789122479188201341064) (lf 85766403784732) (lf 129757942218856) (lf 6789122479188201341064)) (node (lf 4094124061) (lf 8265042150715703230492) (lf 4094124061) (lf 4094124061)) (node (lf 123709890863261) (lf 1004413778584485924) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 90169885884436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 8707745998485074772004) (lf 1409359877)) (node (lf 4362346525) (lf 14630469667) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147973) (lf 136351925076026) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 13556768842) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3473755) (lf 7231970451485188653106) (lf 13624369291)) (node (lf 15906201765) (lf 7516717072) (lf 15906201765) (lf 15906201765)) (node (lf 131405532717255) (lf 13691125836) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 7305712368694143107080) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771907383428) (lf 1597475) (lf 129754989428796) (lf 85771907383428)) (node (lf 135802102669491) (lf 8265060162915189489688) (lf 135802102669491) (lf 135802102669491)) (node (lf 136904298930329) (lf 1062954524547579912) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615707) (lf 91268860657676) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 113262784528430) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 1134992876326748188) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 14966636582) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 7969795161945964691476) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 8117540260117842952228) (lf 13221666949)) (node (lf 417827) (lf 117658683834454) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 1117004865827602496) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 15839256684) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479093893) (lf 3260771) (lf 127555295051826) (lf 112710479093893)) (node (lf 11142328850567594852366) (lf 1117015860944044048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 136353804124246) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 8560136001704948105224) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 1335312) (lf 129755526299716) (lf 12282159239)) (node (lf 8120705081) (lf 9298167903037351002136) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439179) (lf 1004421473555382284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 8117414146134136815628) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 981891933365026870) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 1117004865827602478) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1062954526829281322) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 118757188632596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 103365233573926) (lf 13355901063)) (node (lf 15503515783) (lf 1135043456478969976) (lf 15503515783) (lf 15503515783)) (node (lf 8634058123378647646346) (lf 1135030259721961536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 76974940848136) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224988445433233416) (lf 3375473) (lf 8707746009480191049784) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 1116976278525034520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 9298276023513268551766) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 118756383326216) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 927848735823216664) (lf 8707908146763358076998) (lf 84122774184073)) (node (lf 103916399648939) (lf 8264979100320919928860) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 1004421474092253204) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 120955675049996) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 121508719730829) (lf 1597504) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 1008906378532094006) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 12819300408) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 7305676355290286866468) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 8560118002699601379364) (lf 1597573)) (node (lf 1269911) (lf 13691805772) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 12482773050) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 14966882372) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3227987) (lf 107763548586026) (lf 1138699)) (node (lf 58827831894059) (lf 900819985864507408) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 8265123239698251857992) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 90169080578056) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 3539325) (lf 8707746011679214305340) (lf 1220629)) (node (lf 303125) (lf 83570400428056) (lf 303125) (lf 303125)) (node (lf 12691900407449987498056) (lf 891817738707189768) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456473) (lf 6125057699778824273932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7969822190145161576584) (lf 10940022812) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389140541) (lf 9298077833243826683932) (lf 8389140541) (lf 8389140541)) (node (lf 1008927827197264028) (lf 945860936114782244) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056431) (lf 7231871355800711905300) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 8117459195324550135844) (lf 2483134469)) (node (lf 6509830169) (lf 15033172035) (lf 6509830169) (lf 6509830169)) (node (lf 128107668906181) (lf 1135009369001164858) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 1062960575552520266) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559947) (lf 3277149) (lf 8560136024794692288562) (lf 15944059559947)) (node (lf 1351821) (lf 13422362640) (lf 1351821) (lf 1351821)) (node (lf 1071978770998051014) (lf 8265123241897275113548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 8560090965708674318344) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1677910023) (lf 10939662403) (lf 7969885260326791331908) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 117657945423896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570648) (lf 860280996711710732) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8255266875) (lf 97865930522636) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627467) (lf 1597486) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 1116992771199516718) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12986944728738600517664) (lf 860288695306485802) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034753) (lf 101165002326036) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 8707854084876131860516) (lf 1543577607)) (node (lf 1466531) (lf 1008926176385433690) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 14362001472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016101) (lf 1004423677276291154) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140973579) (lf 3211625) (lf 8707908135768241799218) (lf 1140973579)) (node (lf 3691405331) (lf 702645109048705048) (lf 3691405331) (lf 3691405331)) (node (lf 1089988771729391762) (lf 136354072559706) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389599347) (lf 7969876220142187741192) (lf 8389599347) (lf 8389599347))) (node (node (lf 1253401) (lf 119857706909712) (lf 8560280149878373056580) (lf 1253401)) (node (lf 16711622839) (lf 85766202310684) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 860277698713649172) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067549) (lf 107761535320076) (lf 8658067549) (lf 8658067549))) (node (node (lf 103914386186389) (lf 1135007172595253302) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681079912863791333380) (lf 14630469678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 1004411580500721714) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 8707854076080038838292) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 118758396592166) (lf 13745036271623)) (node (lf 1368201) (lf 900803493189845008) (lf 1368201) (lf 1368201)) (node (lf 59928551710789) (lf 112163608428616) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 8707493781512778776584) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3482023) (lf 111063023042616) (lf 1204243)) (node (lf 466995) (lf 7527091320773662916632) (lf 466995) (lf 466995)) (node (lf 9076798002144061571270) (lf 1826879) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 7969939270536971042824) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307280507017) (lf 1008913529116033048) (lf 129755928952906) (lf 119307280507017)) (node (lf 138001394393243) (lf 900805692213428252) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718491165) (lf 1004396186398179364) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060608667254972) (lf 8560262104693537964044) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8117414157133615939724) (lf 136350381572160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217785703672605851654) (lf 109963377180726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 990896933730746424) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 6789203550022498926628) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 7969795170742057713700) (lf 90117)) (node (lf 221207) (lf 13422362659) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 117659958689846) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 12819333180) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205138888510980100) (lf 3244363) (lf 6789203553321033809962) (lf 9740205138888510980100)) (node (lf 1351817) (lf 837755296490422288) (lf 1351817) (lf 1351817)) (node (lf 59929625468997) (lf 9298077857433082495048) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 6789068426640514777096) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5570453523) (lf 3277173) (lf 118759604551736) (lf 5570453523)) (node (lf 417829) (lf 9297978751853001097240) (lf 417829) (lf 417829)) (node (lf 1777753) (lf 860277697908342792) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8707854069482969071624) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 1116976278525206552) (lf 118761349382226) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 1008892084880932892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977997) (lf 860290893927120932) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 6125057704176870785044) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3326245) (lf 8117414159328276348964) (lf 1335435)) (node (lf 1564823) (lf 13826023502) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 9150485882748046737466) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1062972120760156228) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033517067) (lf 3473751) (lf 129753781469226) (lf 5033517067)) (node (lf 15771984011) (lf 1008908577555300368) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097464460) (lf 9298276015816687157320) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211051) (lf 7231889363602151653384) (lf 7584211051) (lf 7584211051))) (node (node (lf 1946329093) (lf 3539327) (lf 7969903270327254335548) (lf 1946329093)) (node (lf 65424633258023) (lf 7896107267041817853976) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930391) (lf 14966390792) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 7231862344203410636812) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6107144219) (lf 89620667564060) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 136349911810076) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 1062954526426628132) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 8117333085738890510356) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 115459727441956) (lf 9463472261)) (node (lf 15100813469) (lf 1597552) (lf 15100813469) (lf 15100813469)) (node (lf 972888033719779464) (lf 981894675969933376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454227529) (lf 14496292952) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000833945388945089052676) (lf 3473761) (lf 108863597101106) (lf 81000833945388945089052676)) (node (lf 12684927117) (lf 15033171984) (lf 12684927117) (lf 12684927117)) (node (lf 1728595) (lf 13825343566) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 101164197019656) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 13086605328) (lf 7969903274725300846660) (lf 5838921751)) (node (lf 4362543159) (lf 138548666662936) (lf 4362543159) (lf 4362543159)) (node (lf 51133398278219) (lf 1004406080392364044) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 7231952416195958210572) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 878304194132918326) (lf 51129237069837) (lf 51129237069837)) (node (lf 565315) (lf 524334) (lf 565315) (lf 565315)) (node (lf 123709890961569) (lf 12819185706) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050849) (lf 7969876226739257507860) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 7231925408891845099558) (lf 9597689991)) (node (lf 1368103) (lf 123158389456992) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 16912449600) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 5460866824533992112136) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 3178861) (lf 8707709980683172020280) (lf 13892706443)) (node (lf 102816619585683) (lf 9150287705672744402968) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254343) (lf 16643981424) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024101) (lf 7969885227341442498568) (lf 1024101) (lf 1024101))) (node (node (lf 48932092846089) (lf 136350381572112) (lf 120959567364166) (lf 48932092846089)) (node (lf 32439015923739) (lf 7379517370382741323804) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 860288693830090772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 108861046964236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638229) (lf 102265521045562) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571875973) (lf 1008923970718318638) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 1004418177570586674) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 6936723459416915230756) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 6936804524210208047140) (lf 155659)) (node (lf 778263) (lf 109962102440008) (lf 778263) (lf 778263)) (node (lf 127007486173319) (lf 136351656640566) (lf 127007486173319) (lf 127007486173319)) (node (lf 6778560549) (lf 1044940129527726140) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 3359055) (lf 8560090984400371990570) (lf 110511187370119)) (node (lf 15637717129) (lf 1008892084880637968) (lf 15637717129) (lf 15637717129)) (node (lf 121509793849541) (lf 123158724870216) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408012) (lf 8707529810309797806088) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14161191059) (lf 3449251) (lf 8707854095871248138296) (lf 14161191059)) (node (lf 499769) (lf 9297996766251510611992) (lf 499769) (lf 499769)) (node (lf 66526426882121) (lf 1004396184519131144) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440295513) (lf 6789068428839538032652) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 119307817394313) (lf 837759151358033948) (lf 129756868477016) (lf 119307817394313)) (node (lf 4362575931) (lf 7527172387765978988572) (lf 4362575931) (lf 4362575931)) (node (lf 121510733389981) (lf 891817740586237988) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 6936714443421567451156) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7969876235535350530084) (lf 7158066364012550996100)) (node (lf 1318945) (lf 1135020366734786638) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 119859250413626) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1004418178912763974) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3293529) (lf 7969822200036403380274) (lf 11476787339)) (node (lf 1400973) (lf 112155286831120) (lf 1400973) (lf 1400973)) (node (lf 12322848423038629232654) (lf 117661435084876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927727) (lf 6789203534629336137736) (lf 7449927727) (lf 7449927727))) (node (node (lf 702645114753925252) (lf 100066497421366) (lf 118759872987196) (lf 702645114753925252)) (node (lf 93696104730989123407757334) (lf 112160387203096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043033) (lf 990896930509520904) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 8560027917512914272268) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85232590957988797898440714) (lf 1116978477548462108) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516155) (lf 9150593952646429409308) (lf 516155) (lf 516155)) (node (lf 778319) (lf 1004411579695415334) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 7231925398996240449556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 129753378816036) (lf 10000375941)) (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 1044953874296242312) (lf 13690830912) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282196222757368004680) (lf 15570821224) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112710479093899) (lf 3162467) (lf 115460666966066) (lf 112710479093899)) (node (lf 25841409253391) (lf 1008923970718318608) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 119861129461846) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 7305757404690416893960) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429659287) (lf 10939269136) (lf 118760409858116) (lf 14429659287)) (node (lf 66524816023607) (lf 9298122867041077215256) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694811) (lf 12818939916) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250171) (lf 7453331359479384997900) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 13087719478) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 13422362670) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191840) (lf 1004421475568648234) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 111060607123476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 101166210285606) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 136350381572208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478226456770) (lf 1135026961187029056) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040960235) (lf 7231754255613330292744) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082815497) (lf 3309933) (lf 7969876246530466807864) (lf 18143082815497)) (node (lf 1089973376620322978) (lf 10200924184) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038389123694614) (lf 9150593984532266614870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 111059801817096) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252196339615170568) (lf 89620398735384) (lf 8560235114981610897478) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665770) (lf 7379535384781250838556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 9932890132) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 8117477196528920117260) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386137229) (lf 109955995164736) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412634141899923931268) (lf 900819985864589366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 860290895269298232) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 8707610890496253411364) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 101166076067876) (lf 1138821)) (node (lf 1319055) (lf 13690830883) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 900822184887844922) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 1004413780731969604) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3539279) (lf 7969822195638356869162) (lf 13490004101)) (node (lf 1044936279761125512) (lf 4295344144) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121509793849485) (lf 8265105225299742343240) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484331) (lf 6936714436824497684488) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161240211) (lf 3219847) (lf 7969876248729490063420) (lf 14161240211)) (node (lf 4093943829) (lf 963853888912883736) (lf 4093943829) (lf 4093943829)) (node (lf 53332287234073) (lf 1004406080123928584) (lf 53332287234073) (lf 53332287234073)) (node (lf 8120901689) (lf 7969660049559096819724) (lf 8120901689) (lf 8120901689))) (node (node (lf 7969714099905612644488) (lf 918823944650850332) (lf 8560262143176444936274) (lf 7969714099905612644488)) (node (lf 8389107771) (lf 9150485866255372320796) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218653) (lf 12819136548) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 7969732111551181389844) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 7453376408669798318116) (lf 2483101701)) (node (lf 6509830173) (lf 14631067738) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 138550948364346) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 14966931530) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3490139) (lf 103366038880306) (lf 13624500363)) (node (lf 15906349227) (lf 136347495432208) (lf 15906349227) (lf 15906349227)) (node (lf 113813078204559) (lf 136353133035596) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877774) (lf 97865662087176) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 85772108734596) (lf 119859854393379) (lf 8560262131081817030716) (lf 85772108734596)) (node (lf 135802102669479) (lf 9150503878454858579992) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903761928345) (lf 1062972116733624328) (lf 136903761928345) (lf 136903761928345)) (node (lf 8389615675) (lf 93467883945996) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 376867) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 9298275991627431346204) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 8560090972305744085012) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 8560262117887677497380) (lf 13221798021)) (node (lf 1351843) (lf 1117010366271782998) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 1135019264605519936) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016103) (lf 15838576735) (lf 16712016103) (lf 16712016103))) (node (node (lf 13758603405) (lf 3309923) (lf 129754318340146) (lf 13758603405)) (node (lf 11142328850567594819598) (lf 1135030259721961488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 138552827412566) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 7305793433487435923464) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 1597456) (lf 8117540277710028996676) (lf 14429642887)) (node (lf 8120639513) (lf 1116976278525575192) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 1044940126306500620) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615725) (lf 8707709956493916209164) (lf 8389615725) (lf 8389615725))) (node (node (lf 85837127663781805736280076) (lf 100066497790006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 13825065006) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 120956211920916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 7453367402570055188518) (lf 13356032135)) (node (lf 1035927981061849222) (lf 702645106632753168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 136347495825472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 7969624018563054534664) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224996691971784716) (lf 3408241) (lf 108863999754296) (lf 1224996691971784716)) (node (lf 4094107699) (lf 1134990677302951960) (lf 4094107699) (lf 4094107699)) (node (lf 135804250415303) (lf 1117015860944175200) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 120955406614536) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 10939990040) (lf 118760812511306) (lf 101715094462613)) (node (lf 103916399648923) (lf 837755300114546716) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057741) (lf 990896931314827284) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606779068) (lf 127552744914956) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6936696433977169445004) (lf 119857706909760) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 100063074844726) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 12348809272) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 93469494558756) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 8707691955289546227748) (lf 1138823)) (node (lf 1269903) (lf 112163273179212) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 1008908577555349562) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1004418178778546244) (lf 7449944167) (lf 7449944167))) (node (node (lf 1812045835) (lf 3277139) (lf 8560172049193664806954) (lf 1812045835)) (node (lf 10994736874783047434250) (lf 12214255632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306960629901) (lf 1008916275210747976) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 7969732104954111623176) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677893651) (lf 3359103) (lf 108864268189756) (lf 1677893651)) (node (lf 11363464596172407341076) (lf 1116976278525181976) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12691792317210438467608) (lf 1004411577682149384) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905775325369) (lf 6272631652368769122316) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7969822190145161560200) (lf 10469531676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 68723839311901) (lf 117658213859356) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 1004418176631062564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 7305658332095684329492) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 8560181053094384680996) (lf 4630618117)) (node (lf 4362346513) (lf 15033983072) (lf 4362346513) (lf 4362346513)) (node (lf 119310502109321) (lf 9298276008120105762874) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1062972121162809418) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626571) (lf 3318163) (lf 7305793456577180106802) (lf 42332338626571)) (node (lf 1941669) (lf 1117002666804314128) (lf 1941669) (lf 1941669)) (node (lf 999912930287337614) (lf 1117004865827897420) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662171752) (lf 8707664918298619166728) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3691192343) (lf 136350381572163) (lf 8117459212916736180292) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 119856968712216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117012018962432152) (lf 860285394758287372) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8255135803) (lf 7969795157547918180364) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 117660831105070) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 927843783054671918) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 1004403883382341674) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 103364025614356) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 8707908128071660404772) (lf 2617319431)) (node (lf 1351717) (lf 119859854573658) (lf 1351717) (lf 1351717)) (node (lf 99740291233316286277107722) (lf 14630469696) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638241481) (lf 1004423677678944344) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973575) (lf 3228009) (lf 7231970454783723536440) (lf 1140973575)) (node (lf 7717969971) (lf 7379400274593406222360) (lf 7717969971) (lf 7717969971)) (node (lf 1089990970752647314) (lf 138553095848026) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 991347) (lf 8117450172732132589576) (lf 991347) (lf 991347))) (node (node (lf 13745439023113) (lf 119859854393360) (lf 8707854102468317904964) (lf 13745439023113)) (node (lf 136901614297241) (lf 927827290380156956) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675210) (lf 1004392886789505044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389501021) (lf 7969876222341210996748) (lf 8389501021) (lf 8389501021))) (node (node (lf 121506572230805) (lf 102265520652346) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 15033172014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106994141370981130044981282) (lf 1004413779524010034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8707908119275567382548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3342663) (lf 120957419880486) (lf 40133315338247)) (node (lf 1908903) (lf 10200743952) (lf 1908903) (lf 1908903)) (node (lf 42336231399437) (lf 7896125307828606435400) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 6051198663690790535176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3506545) (lf 7969903268128231079992) (lf 1543675923)) (node (lf 4094058533) (lf 100065759117336) (lf 4094058533) (lf 4094058533)) (node (lf 8191327264458147414166) (lf 860264503768612872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 8560235080896750436360) (lf 16712130743) (lf 16712130743))) (node (node (lf 119309428007063) (lf 89620399128600) (lf 8117540281008563880010) (lf 119309428007063)) (node (lf 102816351084699) (lf 918820090991345692) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861196) (lf 860285396368900132) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056891) (lf 8707836057283482812428) (lf 1056891) (lf 1056891))) (node (node (lf 8117414155484147122316) (lf 136347495456832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 9150485880549023481910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 860261) (lf 1044940129259290680) (lf 860261) (lf 860261)) (node (lf 3490065) (lf 6936777502612443775012) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 8117369123332002562084) (lf 286725)) (node (lf 221199) (lf 13422362691) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 119858981978166) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 12617244732) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143286557491204) (lf 3260747) (lf 6936777505910978658346) (lf 9740205143286557491204)) (node (lf 1908901) (lf 85766202163216) (lf 1908901) (lf 1908901)) (node (lf 51132458639373) (lf 113263120072776) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930661) (lf 6936642379230459625480) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3342709) (lf 120958627840056) (lf 10134659219)) (node (lf 417813) (lf 837753097870065688) (lf 417813) (lf 417813)) (node (lf 53332287348809) (lf 1004392885984198664) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 8707908112678497615880) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280490633) (lf 1116999920173121560) (lf 127557442535506) (lf 119307280490633)) (node (lf 9224227824150619963546) (lf 85769423683612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 1004406082002976804) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 6272631656766815633428) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3162407) (lf 8560136017098110894116) (lf 1597579)) (node (lf 1826967) (lf 1008919577168183374) (lf 1826967) (lf 1826967)) (node (lf 57730333745221) (lf 9298059835337991585850) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 1004413780866187334) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3178841) (lf 6936804531906789441586) (lf 9597722763)) (node (lf 1053944578863022218) (lf 1116994970222805008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854107422429315212) (lf 113263388508236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 7305676339897124077576) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321931657363) (lf 10939293712) (lf 8117477222917199183932) (lf 86321931657363)) (node (lf 65424633159703) (lf 8265042148516679974936) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509721) (lf 945860934235734024) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058410315186360) (lf 90169349013516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959644179) (lf 107212853608476) (lf 3959644179) (lf 3959644179)) (node (lf 16980091037) (lf 138548935098396) (lf 16980091037) (lf 16980091037)) (node (lf 794719) (lf 1062972118612672548) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 8560054943508725055508) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 118758262374436) (lf 10000343173)) (node (lf 15100813465) (lf 16644333688) (lf 15100813465) (lf 15100813465)) (node (lf 1044945627757707400) (lf 1008916274136809536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 14967046232) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3490145) (lf 7969885250431186681906) (lf 9887797105876965343236)) (node (lf 15906349221) (lf 917520) (lf 15906349221) (lf 15906349221)) (node (lf 63227757748243) (lf 136353267253326) (lf 63227757748243) (lf 63227757748243)) (node (lf 942163) (lf 7969822176946659196936) (lf 942163) (lf 942163))) (node (node (lf 10268893331) (lf 100066497314832) (lf 8117477227315245695044) (lf 10268893331)) (node (lf 3825655833) (lf 8265105198911463276568) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978131) (lf 882810539720867852) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315739) (lf 101164465455116) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 100066497396790) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 136347495432238) (lf 581699) (lf 581699)) (node (lf 141302345441441) (lf 11409285162) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249018081) (lf 8560172037099036901396) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 97867675353126) (lf 10134560903)) (node (lf 30239724199943) (lf 1117015865977405536) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410282221707) (lf 1008923970718318656) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 6051162634893771505672) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3195245) (lf 7305793459875714990136) (lf 13892706439)) (node (lf 133603213631667) (lf 9297861658262689251352) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106488855) (lf 16912449648) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407239156744292) (lf 8117459179931387346952) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 84626873552489231146975240) (lf 138549404860432) (lf 127556637229126) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 8264961085922410414108) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 1004406080929234964) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 8560181039900245147660) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 1116994973108994106) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311429) (lf 1117010363385823278) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 1004421476105519154) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 7305658340891777351716) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3522845) (lf 7231952429390097743908) (lf 286739)) (node (lf 86441664369572614215221262) (lf 1117002669690388552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 138550679928886) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906709733) (lf 1062954528037240892) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004103) (lf 3408207) (lf 6936804527508742930474) (lf 13490004103)) (node (lf 1515657) (lf 85769423388688) (lf 1515657) (lf 1515657)) (node (lf 130305886871749) (lf 13422690376) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 6272631650169745866760) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013723795) (lf 3506553) (lf 7305793462074738245692) (lf 12013723795)) (node (lf 3825508373) (lf 900803493190172696) (lf 3825508373) (lf 3825508373)) (node (lf 48934106505241) (lf 1004400582565707784) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658034793) (lf 7231790286609372577804) (lf 8658034793) (lf 8658034793))) (node (node (lf 119309428072601) (lf 85766202220572) (lf 127558113624156) (lf 119309428072601)) (node (lf 35738222026781) (lf 109961632350236) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 1004411579561197604) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 7231862348601457147924) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8117450188125295378468) (lf 1089541)) (node (lf 2214830105) (lf 14362632278) (lf 2214830105) (lf 2214830105)) (node (lf 12101532535098123534404) (lf 123157785346106) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257863) (lf 1004421477447696454) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3359067) (lf 8117396152626348228658) (lf 13624270987)) (node (lf 1941675) (lf 524304) (lf 1941675) (lf 1941675)) (node (lf 12322920488879339945998) (lf 119860458373196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 6936777487219280986120) (lf 7449731119) (lf 7449731119))) (node (node (lf 85772108734610) (lf 10939293760) (lf 120958896275516) (lf 85772108734610)) (node (lf 101717107957927) (lf 7896125281440327368728) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 1004423672310235144) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058409375531192) (lf 8707601870102859120652) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10537361555) (lf 1134996726765027356) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 9298167905236374257692) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 1004413778718703654) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 7305712375291212873748) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 7969939285930133831716) (lf 13221601413)) (node (lf 319523) (lf 981902377450422358) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1008918473160097856) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 15570108511) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13758472331) (lf 3195235) (lf 118759201898546) (lf 13758472331)) (node (lf 61026049810471) (lf 1117010363385823248) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 123159664394326) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 103363220307976) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 112161125400592) (lf 120959433146436) (lf 12282159251)) (node (lf 66524279136281) (lf 1008889886931681304) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 9396019212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 103363488743436) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 963870386754863158) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1117002666804314158) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 1004423674591936554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 8707773011286746021908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 7231970444888118886438) (lf 13355835527)) (node (lf 12282290311) (lf 136352529055856) (lf 12282290311) (lf 12282290311)) (node (lf 8043708269824413548682) (lf 123152819290176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846266603) (lf 7305541231908302716936) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 8117450199120411656248) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 963853888912736280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748167) (lf 9298167937122211463254) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 8707773004689676255240) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210760) (lf 83567380529176) (lf 8560262136579375169606) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 7527109337371195686940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 14966489108) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104127525053) (lf 8707773006888699510796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 113260637044800) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 918834384642506806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 1004406083345154104) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 6789167521225479897124) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 7969822192339821985828) (lf 1204357)) (node (lf 1564833) (lf 13691543628) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 918836583665762362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 13154902084) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490135177) (lf 3162451) (lf 103365502009386) (lf 13490135177)) (node (lf 1400875) (lf 376848) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 9150548940839411433544) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 7231862342004387381256) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161436819) (lf 3391869) (lf 8117450201319434911804) (lf 14161436819)) (node (lf 499749) (lf 981868287690801176) (lf 499749) (lf 499749)) (node (lf 66526963769369) (lf 882810539452432392) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 8117234002149041668108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7969822190145161576596) (lf 927831143905607708) (lf 8707908156658962727000) (lf 7969822190145161576596)) (node (lf 68723570860061) (lf 9298059818845317169180) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053652125) (lf 11006631972) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 8560027921910960783380) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 108862657576996) (lf 4630585349)) (node (lf 2214797329) (lf 14631329882) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125705) (lf 9298122885732774887482) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 1004418179181199434) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3178845) (lf 7969840214434912895026) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 138546787123216) (lf 15906201741) (lf 15906201741)) (node (lf 131405532717199) (lf 138552156323916) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 7969795155348894924808) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 119857706909763) (lf 8707854098070271393852) (lf 1237015)) (node (lf 100617327796375) (lf 8265069170114444247064) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570696) (lf 860268902083624972) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255332443) (lf 6789203536828359393292) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 1335342) (lf 12550627475) (lf 12550627475)) (node (lf 70922862567481) (lf 100059853537326) (lf 70922862567481) (lf 70922862567481)) (node (lf 1843297) (lf 1004423674323501094) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 8707664924895688933396) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 8707836070477622345764) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1135024764781297750) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918146) (lf 13825065024) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257865) (lf 15839518828) (lf 15638257865) (lf 15638257865))) (node (node (lf 918820095354028164) (lf 3342691) (lf 8560262125584258891826) (lf 918820095354028164)) (node (lf 1466419) (lf 1135043453861691408) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113218) (lf 123159932829786) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 7453367386077380771848) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 117658683621392) (lf 8560262135479863541828) (lf 14429905047)) (node (lf 66524816023577) (lf 1134990677303492632) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439131) (lf 1062954524816015372) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019293) (lf 7305793435686459179020) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736230924) (lf 107214598438966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940561512800755778) (lf 1135020364117164078) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 127553281785876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 107763280150566) (lf 7305658333200028598407)) (node (lf 1368229) (lf 819738698689216528) (lf 1368229) (lf 1368229)) (node (lf 1679437) (lf 138546787516480) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 8117197971152999383048) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 7969885253729721565240) (lf 1224996691971784712)) (node (lf 3825623077) (lf 819738699360550936) (lf 3825623077) (lf 3825623077)) (node (lf 119311441649815) (lf 9298276029010826690656) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 127552476479496) (lf 16712130803) (lf 16712130803))) (node (node (lf 119307280507029) (lf 13087473688) (lf 120959835799626) (lf 119307280507029)) (node (lf 138001394393267) (lf 9150422815860589019164) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555702301) (lf 1044940126843371540) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513899808129212) (lf 129751768203276) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 123156241842240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834057990151) (lf 1116992771199598646) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 14966784056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 7969759141945038684196) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 7305757420083579682852) (lf 1204359)) (node (lf 1564827) (lf 1117004868713644108) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 102262098100282) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1004421477313478724) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885787659) (lf 3342675) (lf 8560181056392919564330) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 1116992771199516688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097464516) (lf 9150593976835685220424) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484301) (lf 8117306057544056471560) (lf 16980484301) (lf 16980484301))) (node (node (lf 1946329107) (lf 3383707) (lf 7969885255928744820796) (lf 1946329107)) (node (lf 1499191) (lf 1134990677303099416) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 1004413776705437704) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185305) (lf 6567779557548658819084) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 13087506460) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 119857237147676) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976811278492) (lf 1004421475165995044) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056383) (lf 91269397528596) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3440943) (lf 8707755005684329529380) (lf 2483200005)) (node (lf 6509830161) (lf 917539) (lf 6509830161) (lf 6509830161)) (node (lf 128106595131529) (lf 918844280247222336) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 14093639762) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944059559941) (lf 3375457) (lf 107764085456946) (lf 15944059559941)) (node (lf 1548429) (lf 13690830864) (lf 1548429) (lf 1548429)) (node (lf 1071978770998050958) (lf 1135019264605814860) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 6936804508817045258248) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5838675991) (lf 89620398407696) (lf 8560181070686570725444) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187843141784) (lf 1004400582834143244) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980599027) (lf 8560090967907697573900) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 119859854393390) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 12482723886) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12987084341976450695200) (lf 1004406082405629994) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 7969840197942238478356) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 7231889380094826070054) (lf 4764803079)) (node (lf 1315106069256880132) (lf 1117012565295038554) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416455883) (lf 15033172032) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016073) (lf 1044953873624399960) (lf 16712016073) (lf 16712016073))) (node (node (lf 3154255887) (lf 3260777) (lf 103366441533496) (lf 3154255887)) (node (lf 3959840787) (lf 85772107743256) (lf 3959840787) (lf 3959840787)) (node (lf 8929206034056095482002) (lf 15033303136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1024115) (lf 8560172030501967134728) (lf 1024115) (lf 1024115))) (node (node (lf 31337759285257) (lf 123156241842192) (lf 8707908145663846449220) (lf 31337759285257)) (node (lf 16711622809) (lf 10469359644) (lf 16711622809) (lf 16711622809)) (node (lf 8191345281055680184474) (lf 1004393986301149204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389500989) (lf 8117450174931155845132) (lf 8389500989) (lf 8389500989))) (node (node (lf 121506572230797) (lf 918836589504331834) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940561512599404548) (lf 917550) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892581) (lf 12819251250) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 6272640672762163413028) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271621) (lf 3490121) (lf 127554489745446) (lf 13745036271621)) (node (lf 15637880999) (lf 1008889885857349648) (lf 15637880999) (lf 15637880999)) (node (lf 59929625469003) (lf 8265060189303468556360) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 6124985639985762959368) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 3539313) (lf 8117477220718175928376) (lf 5570207763)) (node (lf 4094058517) (lf 8264961083723387158552) (lf 4094058517) (lf 4094058517)) (node (lf 9076798002144061571222) (lf 1004379691844468744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 8560262102494514708488) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520954912905) (lf 107212585173016) (lf 8707836091368343273546) (lf 88520954912905)) (node (lf 138001260109995) (lf 927827290380304412) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839366271999406604316) (lf 1004400584444756004) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056887) (lf 8560280119092047478796) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615890572) (lf 138546787123235) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 9298059833138968330294) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258181) (lf 1062954527768805432) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 7231925407792333471780) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 8560090981101837107236) (lf 548869)) (node (lf 778267) (lf 13423370312) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 123157516910646) (lf 127008023109831) (lf 127008023109831)) (node (lf 827461) (lf 14966816828) (lf 827461) (lf 827461))) (node (node (lf 9740205143287027277828) (lf 3293515) (lf 7231925411090868355114) (lf 9740205143287027277828)) (node (lf 12416491657) (lf 900805692213133328) (lf 12416491657) (lf 12416491657)) (node (lf 59928551661581) (lf 117661166649416) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 7231790284410349322248) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403094675) (lf 3252619) (lf 127555697705016) (lf 10403094675)) (node (lf 4094107685) (lf 102264782405656) (lf 4094107685) (lf 4094107685)) (node (lf 66526963769431) (lf 1004393985495842824) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007061) (lf 1134996726496591896) (lf 120960775323736) (lf 119309428007061)) (node (lf 9224227823600260169882) (lf 1116978477548437532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 882810541331480612) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 6567779561946705330196) (lf 974943) (lf 974943)))) (node (node (node (lf 1335443) (lf 3211559) (lf 7305793448880598712356) (lf 1335443)) (node (lf 1564815) (lf 113260637323342) (lf 1564815) (lf 1564815)) (node (lf 48933166948361) (lf 112162668904506) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 13288333382) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3211609) (lf 7231952437086679138354) (lf 10403029131)) (node (lf 1400997) (lf 1135009369000722448) (lf 1400997) (lf 1400997)) (node (lf 1062970472097415308) (lf 9150512914241415659596) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211023) (lf 93467615510536) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321931657349) (lf 89620667195420) (lf 8707773033276978577468) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 9150485864056349065240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136903762043081) (lf 1004418174752014344) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 7969732107153134878732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3959644171) (lf 1116978477548199964) (lf 3959644171) (lf 3959644171)) (node (lf 138551150198940) (lf 8265105201110486532124) (lf 138551150198940) (lf 138551150198940)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 8707628896098669903892) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 120957285662756) (lf 11074084997)) (node (lf 123156108116120) (lf 16644595832) (lf 123156108116120) (lf 123156108116120)) (node (lf 8560262138234951729288) (lf 1117002666804314176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 14764728412) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887797112474035109892) (lf 3514795) (lf 8560181060790966075442) (lf 9887797112474035109892)) (node (lf 15906152589) (lf 16643981328) (lf 15906152589) (lf 15906152589)) (node (lf 12470512453668972421186) (lf 138552290541646) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 942131) (lf 8560117987306438590472) (lf 942131) (lf 942131))) (node (node (lf 10268893319) (lf 107214597963792) (lf 8560199085085080240196) (lf 10268893319)) (node (lf 8120639543) (lf 963853890657894424) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 1004410478438940684) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 7969822179145682452492) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 918834390481076278) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 138546787123246) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 14966669354) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304157634784) (lf 8707745989688981749780) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 8707664934791293583398) (lf 11208302727)) (node (lf 56628540203047) (lf 1135030262339436640) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 1117010363385823296) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 6567671468958578475016) (lf 8255266859) (lf 8255266859))) (node (node (lf 113259295359110) (lf 3244397) (lf 7453367412465659838520) (lf 113259295359110)) (node (lf 133603213598867) (lf 83567179055128) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 138555109113976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 107212584632344) (lf 129755660517446) (lf 84628054144109948558278664)) (node (lf 67623924883483) (lf 9297978754052024352796) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555817037) (lf 1004411578487455764) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067049149) (lf 111060070252556) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026932878649893058) (lf 1117015860944044078) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 1062954527366152242) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 91270471270436) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 7305739405685070168100) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 1117002671837872200) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 9150593966940080570422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241477) (lf 891820491177246788) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3457359) (lf 7231952432688632627242) (lf 10268778629)) (node (lf 1908921) (lf 1116978477548142608) (lf 1908921) (lf 1908921)) (node (lf 112713566560397) (lf 136352864600136) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314358860) (lf 6567779555349635563528) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14161207443) (lf 3539321) (lf 7453367414664683094076) (lf 14161207443)) (node (lf 466981) (lf 918817891968090136) (lf 466981) (lf 466981)) (node (lf 66526426882073) (lf 1004403881100640264) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121032793) (lf 7305577262904345001996) (lf 8121032793) (lf 8121032793))) (node (node (lf 119309428007049) (lf 89620667170844) (lf 129757136912476) (lf 119309428007049)) (node (lf 68723839311931) (lf 8043681221830785957916) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218701) (lf 909832139095752740) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105591) (lf 7305649324896429572116) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8560172045895129923620) (lf 872488965)) (node (lf 2214830097) (lf 14362894422) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 12483166266) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 1004423676470984774) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3391835) (lf 8707691962986127622194) (lf 11476885643)) (node (lf 12684976293) (lf 123151745286160) (lf 12684976293) (lf 12684976293)) (node (lf 12322920488879339913230) (lf 123158993305676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 7231925392399170682888) (lf 16040943823) (lf 16040943823))) (node (node (lf 83572884127876) (lf 112161125400643) (lf 127555966140476) (lf 83572884127876)) (node (lf 101717107957911) (lf 8043699234030272217112) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622395033) (lf 1044940126038065160) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056315) (lf 6567788564747913576460) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 107214597963822) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 1116978477548830748) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 12819152934) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 97866467393556) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 8707809048879858073636) (lf 11074183301)) (node (lf 352291) (lf 981902379597906006) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 112157702848576) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860028488) (lf 15571083368) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10537246853) (lf 3228003) (lf 120958225186866) (lf 10537246853)) (node (lf 11142112669538808283150) (lf 1135024762163740688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410953375891) (lf 14362214486) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 7969840191345168711688) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 113260637044752) (lf 127556503011396) (lf 14429642899)) (node (lf 4362543129) (lf 9150593950447406153752) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357895706) (lf 14966423564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 7969840193544191967244) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 981884785264377910) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 13690830894) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909216) (lf 1044940128319766570) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 115458653700116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 7305757421183091310630) (lf 11208417415)) (node (lf 15503646887) (lf 138549404860528) (lf 15503646887) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 1117015860944044096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 7453115184498247565320) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 8560172056890246201400) (lf 10035172900632860393480)) (node (lf 1089973376418857106) (lf 1008889885857529880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415315) (lf 1117010363386036310) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 115457848393736) (lf 7986896983) (lf 7986896983))) (node (node (lf 84628054252200188107194376) (lf 900827138058944536) (lf 8560280150977884684358) (lf 84628054252200188107194376)) (node (lf 94905178124558541550600218) (lf 102265050841116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 1004418175557320724) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606910172) (lf 118756651761676) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121508719730837) (lf 1335360) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026932878448541828) (lf 12214337590) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 1004413779926663224) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 7231889378995314442276) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 8117396144929766834212) (lf 1335429)) (node (lf 1826977) (lf 13690830915) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 927843783054721082) (lf 1646665) (lf 1646665)) (node (lf 1062977070777794724) (lf 13154115652) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 900803497552822404) (lf 3195219) (lf 7305793452179133595690) (lf 900803497552822404)) (node (lf 32438747488267) (lf 100059853537296) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793800333) (lf 9298122893429356281928) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 7305649318299359805448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 8560172059089269456956) (lf 7748434236364146507923)) (node (lf 499733) (lf 1008889885857677336) (lf 499733) (lf 499733)) (node (lf 66526426767385) (lf 1004410478170505224) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445145505848) (lf 8559955859918876213260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822186296669536392) (lf 10469269532) (lf 8707908158857985982556) (lf 7969822186296669536392)) (node (lf 4362575901) (lf 112160655638556) (lf 4362575901) (lf 4362575901)) (node (lf 1135030266232520908) (lf 14966620196) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056439) (lf 8707601874500905631764) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 4362346521) (lf 15033172003) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147913) (lf 9150566947541339553850) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1004421477716131914) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3244381) (lf 8117414167024857743410) (lf 1155085)) (node (lf 1548453) (lf 918844280247222288) (lf 1548453) (lf 1548453)) (node (lf 131405532684431) (lf 8265105227498765598796) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 8117369107938839773192) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677910035) (lf 123156241842243) (lf 108864805060676) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 9150512885654113337368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905540248) (lf 1004392886252634124) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8255332411) (lf 7231925394598193938444) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111123) (lf 548910) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 12214255662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12987084341976450695256) (lf 1004400584847409194) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 6936804515414115024916) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8560280132286187012132) (lf 1105927)) (node (lf 1400995) (lf 1008926174237950042) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 1135020364117164096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899593) (lf 1004421478253002834) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3178857) (lf 8707836078174203740210) (lf 1171471)) (node (lf 3959873587) (lf 6715317487938654404632) (lf 3959873587) (lf 3959873587)) (node (lf 981902380672499858) (lf 14630649946) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1126035163082014898) (lf 107761266884616) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 7896026202252887867526) (lf 117660831105040) (lf 8707836088069808390212) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9298275989428408090648) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1062972117002059788) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067565) (lf 7453367388276404027404) (lf 8658067565) (lf 8658067565))) (node (node (lf 86322065875085) (lf 1116992774085738550) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953832472922519257092) (lf 14362001454) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 129752305074196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3260743) (lf 115459861659686) (lf 1122313)) (node (lf 1515687) (lf 83567178874896) (lf 1515687) (lf 1515687)) (node (lf 51132458688581) (lf 1135043453861691456) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 8559919828922833928200) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 8560181064089500958776) (lf 1224996691971768328)) (node (lf 3825623061) (lf 7379517368183718068248) (lf 3825623061) (lf 3825623061)) (node (lf 135804116066455) (lf 1135043453861691504) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 129751499767816) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 981874339165716504) (lf 127556905664586) (lf 101715094462601)) (node (lf 138001394393259) (lf 9297996768450533867548) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 1004393987374891044) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548160517701820) (lf 8117540246923703418892) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8117414157133615939732) (lf 10939662400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768226848834) (lf 1135007169977516086) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 972882535221231672) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 8560054952304818077732) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 103365099356196) (lf 1597575)) (node (lf 1826971) (lf 1135019264605519907) (lf 1826971) (lf 1826971)) (node (lf 57730333745223) (lf 1116994970222854202) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1004423676336767044) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3359063) (lf 118758665027626) (lf 5033271307)) (node (lf 12550758539) (lf 102258876825616) (lf 12550758539) (lf 12550758539)) (node (lf 990904631520952460) (lf 9298167929425630068808) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135037413930598604) (lf 8560027915313891016712) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1946361877) (lf 3408255) (lf 8560181066288524214332) (lf 1946361877)) (node (lf 31339772796967) (lf 7527172385566955733016) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449987383320) (lf 12818907144) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956054201) (lf 6789140486433576091660) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1946378259) (lf 981874339434151964) (lf 1946378259) (lf 1946378259)) (node (lf 12685107357) (lf 123155772080156) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763637916) (lf 990896932388569124) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023663) (lf 7231889370199221420052) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 111061680865316) (lf 4630683653)) (node (lf 6510092321) (lf 1335408) (lf 6510092321) (lf 6510092321)) (node (lf 128107668906121) (lf 13422362688) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454243913) (lf 14966997074) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42332338626565) (lf 3408225) (lf 7969876243231931924530) (lf 42332338626565)) (node (lf 1941693) (lf 14362001424) (lf 1941693) (lf 1941693)) (node (lf 1071978770998018190) (lf 119860592590926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723048) (lf 7231952413996934955016) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3691175955) (lf 107212584452112) (lf 8707755023276515573828) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 10201464856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454455960) (lf 860288693293219852) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980599019) (lf 8707664920497642422284) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 13087146030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 109955995140142) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450662432) (lf 1004410480452206634) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657838145) (lf 107762072190996) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 93469628776486) (lf 2617434119)) (node (lf 1351813) (lf 1135026963804553306) (lf 1351813) (lf 1351813)) (node (lf 129206509478091) (lf 917568) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117020816129425608) (lf 1062972122102333528) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301739535) (lf 3309929) (lf 7969840217733447778360) (lf 5301739535)) (node (lf 7717937171) (lf 8264843990133075312664) (lf 7717937171) (lf 7717937171)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (node (lf 1024121) (lf 8707745983091911983112) (lf 1024121) (lf 1024121))) (node (node (lf 48929945329673) (lf 10939662352) (lf 115462009143366) (lf 48929945329673)) (node (lf 136351858475160) (lf 1008892084880785436) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029675162) (lf 860285395295158292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389369917) (lf 8560172032700990390284) (lf 8389369917) (lf 8389369917))) (node (node (lf 121508719730843) (lf 12483584058) (lf 121508719730843) (lf 121508719730843)) (node (lf 125907840344261) (lf 16643981358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 11946156082) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 6567788577942053109796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133315338245) (lf 3162443) (lf 129753513033766) (lf 40133315338245)) (node (lf 15637733513) (lf 1116976278524854288) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688525) (lf 918844282663174216) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 6272559592575707807752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422773267) (lf 3178869) (lf 8707773031077955321912) (lf 3422773267)) (node (lf 499763) (lf 819738702581776408) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 860268901815189512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 8707836055084459556872) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349909) (lf 1116976278524944408) (lf 8707854105766852788298) (lf 101715631349909)) (node (lf 7010609527555859234970) (lf 10469507100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492372788972978204) (lf 860288694903832612) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056879) (lf 8707854071681992327180) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 138549404860480) (lf 270359) (lf 270359)) (node (lf 127007486189767) (lf 112162400469046) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258149) (lf 1004410481660166204) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 7305712384087305895972) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p33699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136a946c5b10b5a14e2945c5af0b621352944c24103214a1e5d18c31071a3182942c3d102161362941c74307054a06332824f243149fe1e884d8a4fb187c02e864b24f7021493cc8df0fcf22ec3f352158d7e20e690a8838a2db037416946c98c4a1b2419191398bb609ac3ed88d4870b0ec41c24f7f87621d0c1c24f6b836207e27b0c5fd0c951476270851c87af0f0c1eb4f5d849e027414e4f479e8e455421191389e8f10a420e916c9927145c6494f138a1e14242868c9c9e173c4c0b1815f1e153c4e7a3815d1e253d5e7ab8f611eba11e47bf4f619eae3dac23b8f609edb10a42fe83da9ed711f47abcf6d1ed6120c7ab5277809e04a293ac7970f1a1caa939c14b09f9479e1e3866923ce49b28adc47f08f6456a938c03b24d549be1078219032549b612780a3053949ae30183dc905f121c30186650786093c04e803b053a20bc1ee486f917621ba419c20f04320662414c483090a39e23fcc5e70bd21d3a09fc23d0f76169435483af01ba0d8445e88c3123a23e4407883912361fe447b926905a603cc07a86bd0d7e0a54310805b013a00bc33285f9053a20d441988bb120e1f544678829001e176c135813f0de208343c5819d0e5e0e12934c6a9075e037416848f38f5e1cc4343856d0ec61af448a891711e5499e3d983baa4cb16943dd85bc8ef3034c064877900d600aa931c6010eba1a32930d2071031497e92287c10f51066e30486012061065e0cb82110335497608a84dc86530eb4194525b8fc621a292cc509165548b61d4922ca4af00d41ec5255a296121c7b75253815211b2928c1b3035e11b2927c859249b247441c524b917e492648b8806a48f052c0cc52458e7e1cf42fa52438ce21aca8bcd17922a248f48a05179a2f211ec23c8f74a2f345e42438f66a4833b5c77b84791dd548fe10280f2a47b120423c8f58a47702a423852398b1a0e943bb52379dae3bdc2438e70a46b48d48a884851ee948d624184891eb148ce7b8918f090e4532918c5a5047e48b42de922f90c2231646388c4a45b08fc1df522b8e7606a41b641fd8daa045417641fb83f6083c0fe52198bb6486434652298c4e01841fd522790361f8e48987e28e5b1b7c64847298e5a1e3c394522584ba1a2c911c8e71039488602581ed01a9487e3ad84890d1948763e58866a437176c90cc8e31222232a907c6650d11482e1208194a4030f6434691fb90d6239e48388e6a3d71a04324482fa3d620ba3ebc86f0fae47ce410825ca3df1c140aa833a90ff21fc8f5c91110cd477e0be817104514776303803f07b94746369874d05dd468e382815509f9221e119820d0b76203c48e88bc8267031c43f89110fd504b609980150259173e2d685ce90e71c6438e87a88d1f0f3c439468b8d1e174c34548798cc611f434648738cf202cc237482d879610e41f648258e960e02003c107020a08a2002c005000e209401982b924120f2c01683ef0066184c825482590f2001a3e7c64b24162092003d1dd005e0aec7ba400581ba01fc06f80d7006600c43e782b91f220ae400291eb0066001c001882d08ea123c81f866308b2221c3eb8835240247c2416c3cb005a20b46cb8d9323e21de490088731fcd20b601680d50042467a1f4c3cb07d1001643c82b900091de60eb81e1019208a4082882c800b00cc82491f30c1e0f2c016800523bd1dde3bb878d0ef121e615c91ea905b095406a802b03ae07848d144bd8b6612f23edc7db1059001600380050002189c13483f9106320ac413c8bb10f11f3e8ee80dd23a200bc8fd802f241e209c3e78831240247ba8e8c02f23a1485e3c586bf1236485648e88f0a427244443f521187960fba439d1d5241d1f2e3e58872a41f0014000862104d14836439920b9222235a904c4992095481e488882ea40b0084098520390ea22028f4c66523d1480600280030cca0a6a8ffc14b0451226e46b88ff23e91f4e3e9889aa3fb187c1fc51fb84ea3cc28fcc49507dd47de32588d98f9e23628fac64b0bae1b928f9c27b1fcd21d63e78874a3e30aac7f951ef854e3cca8f6c3cb07d9210e4138913108547ae01a8033205147a6471868ca3cf11648eb8834a3cb1a3443f891111c5478e3d786bea3c3244c41351dfa06a10c41f651dd8066476e0178f24a3b3042409851d78fae221a8eac827122620c28e9c911104947461428f72a39f241c41951cd8c42192a8e5c10b0261472646191c791f21fe20a9c14f02a600aa8e2c151029a00aa8e1c147028a00aa8e0c7410366157a3efc0dd01e90ef61d483bc8fbb1aa43dd85a701ba08f42de88bd11861f7c3ee88ad0ff223dc2a780f309021af28dfc0ab05492fd608482ec96032c045fa8353068e2bd25facb0117ea0d1458d4b0186a20d0c1a78b00a37b2b1c5618507157d46ee108821903f146e61208149033146de0d781b308e146d6243910ea3671e543c981db03ca08a28d8d1b106160bfc85451b1a1660be486e51af8426086c0fc4ee3883610a42128ee284bb092c12e51a984aa17a41728272a34f469c18591a8a35b1e543c6829f070946ae3ca878d03620e0a8d4c2f9061e3fea8d3d0a920260bec86e51a580d6468e0378228a3431e4c3c681bd0abd466e026919aa33f012c098519da33a467c01780331e0d467e8ce8e7b0072398a8cec031006e00f4732519b891e0fba8ccc23f0775) (ReplayFast.packedGroup 6 0x1d342b1531d833e074298dc14906754c6622692e18d4e4b8298bc0df095e108c35f531581ba4c42989c04b01a94c461de92eb01e54c3e35492ef25aa1af2986c1a90e760dba985c1a90a9d4c26109822103254c1e0a4833ca4e349c42de523fa47e074a982c61307cd4c0e09e816ca6031ecc1de52ff8486164c2e652fd848616442e652fb8366158297cc63708254bde0d185710e62153a97ac45d0ac1488e911868ca5e7118405a52f191f61afa3bfc45d0d8306f43a685608d771b043bf86baa5df08c4976c7bd07794bae3fd8860a5d31efc1de52e7918a20fa972c7bf077a4b8e91785bca5c3037c25652df857e0af425352dda38e03d296dc8f70d7d4b660e9924b0b794b5e3a08560a5ab218c47e52d3848a14bc2e752d1a59616fa967c80310c14b362de92cb918a23ea964d1f501e94b1e35682d2a58b03d48fa86bea5871f4c43652c188f640a293ec221033149c63b188ef117d49ae95e9267a39203d292bc86f102548d641b8814a467129c250845d0b3548c603180650451487e3ea8812a403083446851fd81e61af48fac7fd11f9479e1fe84fea33312cc20a516d81be03d28adc1150daa0bba7b6c011003a04c2491c6010ec504fe1d8813e8ef3012c3bc48878b4a221a490c3c32401247e2fd91f48fbb159c3ee46c9849a1b2248ec42324f9226e2fd889a9237180490f4917875248c248ad2352465244e240915a9223121c938490b806a3db2483c0a323cd0fbe1e783ee92070ebc8b648f98752499a463c3c324d522ee1e1925691670f148fe43bf87520efa168c3af05a10a76127829c8537093c14d47df84761f7a2dec5a50b790fde1e283f687f70f141fd432b875a0caa135c24d04d509a6126826885a70ebc16942cf875e0b3a22cc3c708b10c9e1d6832686d70eac1b542e184a20b82432c3a923310eee1d483ba87730ea41dc43b787520eda1ecc3c307b10f561e183d487bb0f0c1ee44c9879213221fcc3c507f1131e1e484c68a9f169c2a744ad8b5612b2407c865101d218e43288629083219442047fd90ca1ff2106c8c70419202e463880a9123231c448487d918e22ca3fdc8c70ff5215e463887c9007231c401400f90ae003a411c85710451fce42b87f28fd3215c3f447d591761f52455c8bb11551fc645d87f091ef23e447b488f91f2223a422c90b1089228648588a091df245c48a48af922e22ba428c91710a1233e48e88ce8fb324743ec48ad923a22b244fc91d113d222e48e888a909f24744274849923a212246ac8ef120522e647788b8915323bc45441ab920e06aa45bc907116d220e48388828fdf241c3f748a79226229a40bc911102d1f2648887c8912b244444a478b92461e2a469c91f0f152346490878a919f246c3c545db91a2176a466c8cf0bb5232e46685da902f232c2ed481591aa176a409c8d30bb5083640a820c9023204c106480f902e0832402c81104191f66407820c835720140d5400f8fb2003a3eac7d5001d1f463e8800e8f9b1f3400747c98f92003a403c2330b4a16f445f8917100e06840e88733117a2474427830506d94afe028921086d30eac1b4436d87560db21b7c3ab06dd15362d3854c89cf16a427344eb8b5213aa274c5a909d112ae2d584aa895f16ac2574457878e115a22dc3c708b511561e3845489970f2426545bb8b4a16ea2dbc5a50b6d16e62d285b8a3f30f2c8fc52ad847e4ab2950c3b125410fb61e583eca5230f2c94852738b6249ca941c3b125054a3e1e8928ea57b08f4932522d8f7e48b2936c66924d949461e79250a4a70f3c929525d8daa497291dc3cf247547761e191dca3a309648e8522b875648aa914c3c5245120b6307882c904b0ec441251c18b1a4702260c5b30981466e1e7919a87d70f2c1f5455b8b5e156a1f3c3cb07cd11ce1e7847288db0f3c236446b879e11aa5fac25917e912ee2d984ba897316cc25c44bf8b6612fa19cc3b306710cf61d9833c867f0ecc19f44d587a213521c3c3b1070d0e061d8838086ff0ec41bf427384aa09ca8dfc257237d0ba612c82e885db096417644dd87a2137226bc3d109ad104e1e684128a0316c428044ff8b6213fa27ec5b109f90cde1d9833686770ecc19d42f184b20bc2175c25905d50bbe12c82ee854b095c1524415879a1052208c3cd082110361e6840c881f0f34207446f879e11ba238c3cf08e1136e1e884da89f316c427c44fb8b6213ea2e5c5ad0b95158e2d785628abf16bc2af455d8b5e15722b0c5af0ac146de1e791b68b9316b42e445c78b5a171a2e6c5ad0b994ac61e692b0a55f0d6c95752a98a524aa2945c3d12515468e2d891a283fb09640fe51ef876647ba95dc1ef02594ae646088019216200295bc1d90451212e485884aa56b06c40f946358c6a18bc39251f98c2647e2959c2450a5e0662958c0730c6e10521edc3c307b54abe1d986fb02920cea956c5a50f7e16ea8d6c1b923594aae3a0858d0ee513661e884d8a553052c94b52a784620e34952c1a103a14a8e11988c903a22036432880ca5431d0c1c045bf8b4a16fa1f6c04907d94a7e1d98149066d4a7646089099216242294dc78f0f2e1dba26cc6d509b14a660d780c903e54a5e2d88701080613fa26cc11509b14a562d6852f048a1f0c2e5438387620e0a949c20f0432064241bc857106d0fbe24583eea523014c1f7528f8216)) (q (ReplayFast.packedGroup 6 0x116aa54d48311d9529e38a864aa94b1814a51c03304b9528630f86489c1f031c9b288789a2b34542118e0ea93f20d43f8944aa93b00f46ac8cfe9ba717b41524daf9b5e09d46e9549b8cd248d49365499806a21c443487e911b202141a68f609a33106c2148d18a92f525c2ff85fd1b0d525e710860b1b41525642588049ba7374c6d754938bce1a7aa48c4291ec1228e44788a2a91f50bc41c8902a91b111429d548b80ba0212a21c15928855226008801d025d374e6c9948906060c3c13b8dd2a9130ec41d982eb05d217a400e8272a90f027406254858fae0f62a41c82304b952061d8947f8cf202cc152534ba696192aa3ec665102d51ee33484589ab300cc0188d58a8f3005490854778bce11baa3ac7d310ed51ce13d8448a44f489c12e54718b5603841064e5d8faa20826fdc63700e609ca6fbcdf70e261c4472e4df79bee1c3c6fd546f88660fb2a36c09728d7006c06a5469a6e60742a33c1630109519630792bea8c7027c41087f1018d0fde30f83f6a8c3154491d545f80d2104aa2ec0a30cd2116aa2dc09f018d516624c9210a8af10e4a2ac60f07cd514e1d883b3022a1b5417854518cde1a7aa27c04907d520b6028882ca89b057448e544b813a031aa24c6651eb9511e3f7881ca88b07b48cf54438e0e0d7aa20c4230c3e01741fd543f89da4a12a1ec62d082550ee3658103099150e6085812ea86f10ec1f6543591aa207aa19c43d0c1e0fb2a18d1c927f950be35486bca7ef143c9fb542d873223e2a15c3ab0e66233a9ddc21304364eeaa14c3930732304aa13c38f02861bcc16b8343065223e44248858a84b1ef4988c23b2621508e431878aa8431344280535b8da64d6aa0fc7330ec550767dc83192025506e060822f03a5506635486bea82f18ec9d18446a6bb03849ae490d8296064a44fc4251ec1200e02d803507af021492d83d68fff1bac09e87b7047205a43ff8803113e2434274871707e218ec2225415837a1d342af54138f8a1c9aa08c7c52801503e12293798f864de2a06d2eb077d502e0d094098e660db2a03c3a11efd5016381833ea8071ec42b485bca803090c2e553ff8f7e4ff29b8c23d26e14ff611e85bea7f71bcc0a1832aa7ef04f437584e691a7212c429485190a2234a678c5150a1233c2404c8f710113c4e2b88ce099d70d3409d86ed0655324e2878ccc968b324c5a78b250a162d12649cf13192633aa5a4d3f716812c8e5a48b22a673144c2888ae29693144c5a4527182aa14028bfc239267145f63989270964745f464a8515164545f62838509164d2d262888505169145160d681f282273d5c4899145090e45fa087c113021e08a27bdd17d1ef611ec8ab53f98a26323a9fbc51116414fd62b9857517494fce3db82390a2a4ce29f8c23707321ecc1a783baa7df0ec40d88228a7db161c2e653eb83620e129f4c52f23d94f9e0d984630ac14bce07192f2a75b050c9d653e583c6001a9f1d3b5234d4f86028812ea7bf0dbc9eec85110b54e269c483d8a6d30e8c9b452e9847e4ba2941c1b125054f6e1a18a9ca7b3061c0c28292a7af08ec93487bd249a21641df536b919e4daa91fc22f0ff6202c91f534d818208bc9a693d5a39203ca426c1430de608344268328a3431e348d04811902203ca9e4d3c9036e0ba29e9c05b04d54f46040816ca79307f49e482eaa79f047c11681d0a79b08cc9a653cb8e621d8a9cfd39f03a14f26369855ea78f1e5c8e8833aa78b011404b414d829a0cda9e1c88f11854f0606993bf873e3daa9dec3370dfe0bba9ddc0d303e54ee616b922aa76f0b5c1b653b582120ba29d9c15509fd4ec60a584fea4e31ec493853af87a20f3c2ae53ad8de60ca29d5c2f924554ea623281bb0ac14db635387f50ff6222c47d936ca74f025c9d2c01d02514e8622e93a0a74701dc07a53a18f1a1e442b0821b097930de3998731186d4e7e40588549077214441d539d84c6240a9cdc80110094e660c3812c900f15dc40353978296479a9cac3ab109e1f641b6813505aa0cea9c9c21b0ac14d2e46c88ca902712bc256861f1026116a8d0c1bd269646829c8c7f310e14e3e14e805b271b1f5441a531d823a4c7299dc34526754e2e44187d0a713192c9c3c8d910d14e16022812ea7071d2c1508384a7030114918802aa6ff01241f452f58e824bd29bec14903294dee0d9858703f14de62c785cca6ef22bc45f5375877a074c9b9c80b10c14dc606f80f2a6df06b40d7802aa6db12bc20f86be9023471c408488d915e22329b5c8f10d794da60d88f7e8fbb06a439d87dca6cf1e3c3cb8774a6cb1fcc4765363854a0b229b0c6fd0f514d7e227935d8d5a12b29adc6cf0f514d6635682d0a6af192c9aac8d91035475e43088c50b7d204e8eb8812a6a700ec063535181ba1aa48fe530187364c029a7c0dd01e54d362bb87b10b794c861cd9320a69707f41c151ff8b6247fa9a4c3bd0ec623bc42d5347824e04940155345912223429a1c525248d4bfe3e192fea683020407a47ed818e192c46c87eca67f08fc972533d847e0e2497252d1a5a21af299dc23d0102144c99cc5bf257205b299bc44d09594cd602683e88fef20043fb5333840a4c42998d1c90b7d4cbe92687f4a65b08840c8532b8e76113c2a75329848a172a993c3bb259e05b2992d1c506794c8e07084aea64308c42bb92e4a63f) (q (ReplayFast.packedGroup 6 0xac43b784a51c761d6c50f44dd8b6216cc310861f1b5a4ac471242b39c9e17f41598485007652ac43f83dc818753d40618e3e856753d471f40c3818638ca0a0c5b10b665422061c5d91c92137470c84850076393c2fe83dd10ce22542a184cb098e050407c80092426027c22b86690cc621a446c886d1172235443887f30baa02dc061857d0dca1d7ca488d131a160acc699457d8bfa0f7443887e90e2215f40ac81872982343a2bec7110e0e140c2d685b10a7a127c2d685af19721ffc59740c3813e140c05b85ad0b5e01dc022818501861c4424f8cb927e62cba061c6e50eb204a40e080c30afa376e06f823d1b6f4cc407a4da58b6216cc310861f1b524ac470845d787e2111226ece491c9e1e4c3d0872309ba384c70e870f0bae150ca7a8e1a8baf16bc66c44dd8f421e4c3918e491c9e13743878e4489bb00ec2fe950d10d2236426e803b0bfa16b42d785d72a1a336466f886d0ad2544a44fc54319b1137601d85fd0f361e4c2d685af2a1a219c43688d509ba336466f85690ad61b946738ba30d861b1c3628773074654dc6f144dd8bfa0f0c2d885af07a2497408584dd0d861b943ad875f113e36941258303102e37a46ed8dd50cd20acc6db489f913e38241628e5e9b4b17f41e18d911b4a35f46c28251102e19a41598d789a5b16b42d88417085214f40c28d2c9b6b16c42d986210c3e36d49588e2eaa2f150c2d685af19aa16c466587930f423914283850919b2545c1ae872aaa7300e412e553782120bbaa9ac49129d50fe6030862707f15166026861328b154b602691f92a594a7694e87169927145464955338212013c0975531838204b2a97c4790cc622643e9888310da116c00188c6826704cc22d552d8f361e4c2d685af092e165c2cc81f10ee154ae24a95298c264afaa93c47b07b954962cd81c1018d548e00a84d6aa4316b42d78ba519b615ac670551f8b5e16cca8ec0b30cf211caa8dc48b2a2954663a8859aaa2f16bc59d55158b5e16cc236846b0026177c908551391aa1b92a88c5691629543e2d885af29dd52f602094bcaa1b12141ee550b821204ba9acc0e126b1542621a94e6aa0f4b2c2de5505914e21a2a81d29d0b6d54063f787e4a9ff1ef4353823b29fb4b6c1df54fb8f764af4965d2cb0d7d214639d8851277153e63de83b8a5b74b6c42f54f7a44e021aa7ac5b10b5e53c2a79c10924ed53c608584d6a9df0f4492e54ed8eda07bc2cd54eb8b5e16cca74c66f08d5539e034840ea6eb1f0c2c99400a66715e4060822f0f5e0e6c9999374a9cb2e94a71c569173953863a681bd07094d263d98731269152e630194b8a5f301cc97c54df86ae0cf2a6ec4250bfa529aa6dc06104d152ae04f847f29553a067408303060a39ea740ce8106323a3aa6cc62d082147ce3f891f2a44b1d6c912501d8092014480e8e88a937130c2b2949aa9af1d042ad549b8ab6150c23f8caca46b150c65651398bfe0972820cb2b0a2a32ba80ec319203940ce37286870c8d407602980491d3118fe33c847087c70134024805300a2184c1f283e30c1e18fa7f8c3c90202026c3e44f1b831a05ec1144e858b2e06cc2d04e7d8b2e1684459c1b30ac51a0629f86f90a6d18fe016801500260044a6986811cfa3c447eb85df0bee17747c8825d103a239c40c824b07921b144598fcb0cc6120440b86890c7e31e2459c6c504ba206444a87cb08e211bc2a084a90996131c00484df082622cc7e44e7f86063eba22cc09f0cc6116273ec3c91d1639ec73186c5049617842fb8303062a0c3c7408e851d060bb4177832d06c20dc473e8e7f0c42199491a94488d03005400980110d020c6474c46818bc217dc78d86810632227618290008fb7187c211805d07f11a062ee85f706321b1407e85e10bbe0f2418b831105da0bbc3ed887b113a238426484cb09be150420984711fe2187c211805d07f219245018c79089e205434090409fe30d84807901d207a40cc196837109023f947f88a130c42526a3edc361063a20dc3ed8f2122720cb480d900b28920dc47f6513986c23faca248fe306e23f7278dc6c507923c6ca6b4f218c424f4a78dc319062e0c4417682ef1e5a3c8478f831d065a0dc478c8f1b049a188402d86652271535e18283191e39535630f84230c95116624084589167108c45954d39faa534618c9048a4c3199412e92611eb9533e24383d8a4e31c1493851e5813e198c24091e508b1533601c80331cd5532e14f81b906fd53268f0881aa98f154494754c5830a14faa61c517175534d63df85bc85f70bec6c98289057a34ec1808d349aab11e46aa46cb84624dd2081c1030d96132a17dce031b260a2417d4d5f82be021217dc31305f6357aa60c4290109243e431890ea96323544745461892651826c3c7b9077d354e2a894ad09b535163ed88709a730e5460c4289a962364ca5b828906220ae469a428987620ecc17482eb0bda008415286c32982361c14482b91a890a2615c83c31b5e093469f8d39050e0a243328cfb1aa6242c3109256a9830aec15c8d54a97f0a0469f4e21a3a609a26c3d4b10bf6181c71082851b0d52f63eb83dca97717a42f0865ea8db010ca3654b987ba47ec34454b787620ecc9da51fd8d0e47f2a5acdaf04c60a4aa59c05b010952c61d883b3276a52be18c8d68a95b005401080d49237199448d54ab8a86) (ReplayFast.packedGroup 6 0xc0c18c8fb29c7f10a420e91649c773bd420d8ee09c6f087c10e8e35a6b60bba717c23702d129ce118823b046e29ca715c57f113322dc44c4e299c52120c23c91249c53445423e910e9c4b2dfc08f8b109c3f19e405985950b1a11c2709c6a701be218442f87fb112223dc98b80f49c133f4c18c90469c0f1abc2fa4dff8b0611749d085cd041e084c2b08799097937be06e93d52579245e3df89169bd3037c35384ae9b9b02c42ac84709b971e443cc876e9b931f043914dc78d4e53ea6e0c23303a1074e11981d29b7f135c6dec5e128f136ee30a92909b6b0c641828d7c9b63321c2848c8a9b4f53945cf4d2d8bc200548f64d0f904e208226ec61500a613722bec5b10b6615f2685c033227133e640288e0913716c42d9889a946302540cc489b9bb24ac46d3480d8b6216cc6d992b11c551f5e019805b0f17489c04246b78212012c09746898fae0f6a323c7e910f5168e23b92348b3b36b41ea4545857202646a744dd885e47b2162c24f0bf251f2062c34f018705a496783ba8133030c2ce80c529d6123444d85af0b6619bc239809929d6123423a95351c9e365c7248e19058a28c470388710fe6072c06340c59ada16746cb8e550186151470c80c3018a343a0a0c67f0c8d03167278e550bf200ec24380c30a8a342c0a0842507b221ac47388710fe6219c90383c309ba140c2b287930b461e842d7824f013a199467c9449018a2484a258689102e1c8c1d58361186e06841ca822f0d6a1adc30e81d1101a1e2a26ed4f50d8a38fa0a0d4f52a3e137469686c502823722696d4f50d8a386a26ece192a3e05046e58d2d0e0e4a340c387111b750506243803b0bf20504332809d090e00ec26e4d2d8bf234b26d6d3871ec134b61e185ad0b5e244443688d50dca1d443ae859b03de36f2685c5451c9e17e4a8f8d0b1a5a37346df83c329ea3724488886d11aa1b146d2c75b0dc934b6727854529ea199412785f91a5a0f0c68e8db51cb21b1492b89109a5b199412785f91c3636946968e1e9a17151472785f92a3e36b4a7a8d0b1b7e386c6d28e1f049e1994696c3c909121d6c36292189a17547c69687111a1534b6243803b29ea1c1c68e8e591a5a1b1467c4dadaa3e393c3878dcb1c3a396c68ec3c3123647ec4884d0b850236ea67cc665049e17e41e183d910ce21ac40b88e70c7a1a222a2c79b0f26546c3b7951508ea546ca7a8e4f2a3e11342fc85ad0b4616bc2d98dc7049e199467c8e3f1c920f24362875b17c2331c6708cdb24323394354935d0f76151430e9344923b00bc48e459d9a16167472a4d13804204a22cecd13018634742ce47ff90e21fcca43459d9c9e167424484871c92546c70c459d8cca00e42ff85ad0b5e1ffc410881d0fe2239ca25868d03821d442ce8dac9a3b11d468980391c9e17fc68e91f3289534760618d131c9e347423a8e4f1b5b00e42ff8e49295219942d685af0d1a36462b88d798aee335268ec475007217fc2458e190fae0502689c0c31a1f547c6e347ff80721ffa685c0c329d611d401c8e4f0bfe343c43881411a15343e01c88051c9d342e2d780c30b6619bc239809929d61234a9a80391c9e17fc70f91f308ea00e406381cb057e37fa65cc109025119a61ee9391018d13762d685af1a39030e061866909ba395472785f9197238cc04f86630902343c6858d969a1f16b42d78821103a1fc46894d0b9c9e395465c87ff8bf209723acc4291175137626e8d0b018635b43348e550cc6027c68784dd0eb2121c65c8e4f0bf216b42d787ff1a3b21c443587f31a27239c063868d0382546226ec0c31ada19a46878cb91caa53d472784dd078e120468e8e1b1c9e36942fc86c5056e0a9c6ff8d131b7d347672780c30cd239542408663013e32e42fc85ad0b5e10a445d892110e21d443f9952489bb17e426e8e13090e10a445d887110d21fa446c82811bde3d8438387151c6e4a3413a8159296636b2689c75d2501343e65c8e551c9e0a0c6918e33009e185490884750bf2027c3318d0f0d1a23ac3f387f1018e0704027861523da105c096827502b252cc6d84d0f8b5a16bc3a8859b03de1d747034d0b8506347265cc039005e365c1418d22965f060c0974a318bfa050250fc4292931227e2d685af29d9226e01d802f1b121d661418d168cd3030c6b686691c9e0aeca9594f5055a1d620a0c3d90852106c2128e291a46050472248058bfe520a334c0391c9e17fc33487d70ffd19a6334952b0606375a334d52b1c9e543c15d82ad0eb2092c2ff8039100a2064410886f0ffe384c70d8da51b7e0f1c3628669102d201601c91388fff549c71947598b6216cc6c48d9b1b2235e41e185fd00761b14a93824f0cd2219c40b86210c3e15f66bb92b11b190fd6a9880c6856708fc3df83bf245e4ab2158d39107b1030e6b694f51c7e39240618e330a860ac41598503016e393c3cd87930b5a16c42d187a10b5e16cc66c949b19aa332c65f8a310e4a128c1a081870c2614dc59d9437082e10bc11c813d02d22b0440080df118238a467c8d23100a16fc1fa802f1fe21d6444d42b3a9ea1e4c3d085af0e46227c71f42b19c9238cca7a82b11c9e1c3ca8b8e5685631c1c72785ad0b6214e40c387111be9030e72480b71c9e1e6c3c994f51c320f0c2fe803b090a030c1598e350d8a0f7443384dd102e092c1278d911b82)))) (q (q (ReplayFast.packedGroup 6 0xc0c85f55dbabb610942158ec8abb7445c2138ed0abb30e7463b4ecfa266444c2148eceabaf143c6435547aa8e143428b8cd0aa8f551c5a055d58ce60a92ae9cef1229610748b055d18ad63222ae7cef1229610a48c455cd8c621032ae4c5dd2b91307663a8b85072a3072abbcad9073a2c72635d57716812d0e36f8b42968b2e242b58c6a96472c8c5a24b7787160e5c1cc8b76818704f406154f78c0a53daad9c35117f5168e8b9914b2306168c8c341d5872e56cc9b981d4ab9714442838c40a573183495c55c98bbe1acaae3c231072e56cc9b981ccab8b0e5c1cc8bb2ab870e5c1c58b74a2df45bc20e9158ab83029c0528228ab7f004400980e689d304441b982e8895f01b420843f38dd60fcc25784e8ab7b0b5c9d655bb8a0e2ce29e1d3c319bd56e628a8c5cab6f095c12c89f324b6276aadac211067556ce1188397077556c6a708598a55b0d4495655af8bd217b43594169823e0e5c11683bb10ba2184400880b02d156b610884fcab571baca1555a787fa13e2aa6c25504b20ce20b4d54d02d14e7ea05839503424e7a95cc6290cbd381e3588e06a24f4ae40b3511982aa569c9384f53a24e3d4c88c55a9869e030a9d8d3b129364d0a061c2370185569e36a833e8187047c1cb80c2ab4b012c09555a387a20f3427c54cd86965332ad0c3052005567e81d841d205d56760d981f4ab37039c114559984662a12a81c5890ac14b8e11f839725c516e6a8194cc83a7074c2dc559787461dc2acad27f0ac5564e8c4914b08364582446d32b111a4d7aac8c6df17bd563e399836a8baf01dc2eb558d90960ca2ac5d10721e6106c87455898366162c2b055878b1a4bea428c5a710a15616010801d01cd560e8508429213155f60aa833ea547047c5d04851875a2142925d2a30b793916abe8e44913b396444e8f9083a7492c0e955818e223dcaabfce711ee610a47ac557d860a0c64803557b904e536aabcce9f06063ae2abbc11f174555d68248e5b9cb640a2ab9c219067d1f8e09d925c8f9b1f8c3e652e38aea4b8aab8c7bf25c74b8c432556f8dd613a2ab6d28f24e53ffe3dd85be9c8b39147ca4e579cae3ffa7a3d2b108890cae425832a895f082425747d19e8e1f42ab5c4290846409aab4ce99205210a482455678a12333aab2c04107b95556aaa8ef6aac70dec11454f7806653da9cdd39b02d14c9e3d99326aac31d4c46752ad872e4ab2aafc1bd036a136aaaec155067938867108818aab7007404b485790ae23eaaacc51327f945c6782915d083a45c2aabc3a30ee952160209484aaab4544aa9c41d22cd03be8e480eea9b7189ca6d5551842213faaa7c2110b9d54c68748ec3083a43ca8c0c42122c945568c08f8108f645727bcc1112a6123e6118839b11f122be8ca8f79090e45520ffc8af10b505be08f816482d705bc0ff816aaa9b080c0e84f3f86063cfa403c7b1100d33be6798b530a1233baaa5c347152d552658c835318e5551e2858b38a64f08dc9935545892e0fa27ffcf8f060a3ffaaa1c0650a014a763db929caa8316243b7553fa08a40a42138e989dc73b8c671525b837a0e1a043d25b010d54f62418f22aa77016ca5555098a5a14bc1af490f921e0eea77ece992a1240a2487c90f0e2d3b8e59f851519b93b6636f8ce48fa33bf47718ed8835706ac3e8553580e213d4209553186e60bba5a4d3c31691549e11c9526a67704ec99d55278a2a04ec3db85bf11822004425925d060a05a2a92c2f9200153b680694ed1d213f7e1828fde906b1f9c41a551f8e62233aa8dd1fb118d09a68ea8268904f20ac4139228aa33106481a550daa1a546474a84191d2d54662108427204d545e24084aca9bb08fca6e551390ba212c9fd549d802652729d8c5252761543674d902b083a40daa84c41d206953b620e900ea9cb1f2c1fd54df80623a5289fc423085244fa956d2ad245e2192a6ec7bf23ae219294ec511253a16faa66c6ed0e2d52ae01a80831e97496c45d4f499e9611e47a44f5388f63d4aa4ec01b012d526e0348410835b06b408b477984aa1de2426c5a9109924863018920a6631bf49984e7f847639fa71fce3f229d36963008da4a2fb15a48be548f8d52523a987c7bd261d4c5611d9314900f0e4c4034e3b9c7e38ea71bc1111c6d37be11e8deea93300eca9354718c4253729fcc03b2a1934661d794709a2b346468a4f138ad63c4a9e1c51527f14d7e070935ea65706a4995534f84764d3a972c23d25c93eb630593c282a305447d654918292537aa3ec0412999508637e9420a8170e54a05547984b652729f6c24327d94f9e2c593e6a60308c4980537b84864dea97ac58925e94d0e122934292230f0c488490b8786242a432c7bf10c94fce08c8544a38316bc8e053c380820f623acc5fd0eb14ece04e866505354e86303842707b54e462a88470a70f013c9a2c1ef02614cc62f985f102a600ac20284fea62f001c0985291808a0614097528d8e0a4eca940c6290c561ea292ec6ed065148d62de93c3095d489e0d9855ea3e7090c2e444cd8e8a1332887c071081d3fc610c821103e913360d984cd0b16157a7e9c58b09b53ece03682289f5b09b419e4f6181be12aa73fc3b7249e240a72fce5f1cfe38fc211914e9cff38ec76b4e5f9cbe38ec7694e5f9c7e44da72dc41b2069396618c8e7e9caf0c0c18c8fac9c8b) (ReplayFast.packedGroup 6 0x5a6e37c969987fa479c11084bea81b503407a556f827a143cab756978a420ff422453d1846a4f42b47c6512d1d5a563cb85271b915a4e3dd93fcad230a44394568f8cae4912b46c7c10edd5a2e3c286bead133c1c1828f1cad0f008c23856858df213fa269c4d30ac55a063e2852d0b8d584630791ecab9b19bc2395447881a5734a14c6330f513096a148c24a73b49bc0fa53958946127c664c61323d91cb63968c8e994318548f643f38a160fca64ac52f0b91315e3e285310b9530de11d8e76979b090c2c88bcd0b9130a635495d698470d5c8dc4bfb87260e6460c4bcd8b2259d4297853101a6164412185cd0f564f045e68bfb0712339cafb8c23185130d611d83bc98533394b408c629847217c47b8c9117c23394322941897f707ec0c391af048617343c8878f0a5e149461491b1097e4ed497c9490979b1b7c2c88243278217343c787ab0a5e14942989611186a311c6508bcd15763254611823b0d52509c1de8bfb10b25244926939c986b164412193c10a6258442e6878f0f56149461a8dff186e56446688c61158e30c466c85a9047603740d49427077a302c42c8357272930eea23944a986b14c4b089684985314bc29285310a0607ec0c381852d0e30ec6648c2518520e2c62b4c29987230d41f98c28984b31241c58c24999332446648c5798be315c1f98c6899931ee41a88f411d7a0ee476c95f701d6384c6634c3b98762b5463b8ca3199233dc1c5968384765a0ab43c6df2c225a1464756838f7a5a0ab42cce318c22b1c66287af04765a0e70983bcad0308ec97655d78f6a575a1f9c6a70f6a191435f88f511f622841f9567fa81a03cab3ec149032159ee1e583cd1cbd589eb138fd487e722441f956798c5a197ab3bc59123e559d61d296738d3a1ddab38c05107d159be33a846a9eaf217442c884b109e3d5c19456338f6a58ca560c741158159b613b833eacd70914b34c5312ccf1f142e756658c26125434f56279f7e106c7e44c17879a589a5becb7d182e0e5462b4bb1871e2ec2b27c7bb0f6231d2b24c60b2c9d58260f69648abd31edcaf45161846a58223f1c7b522c10d361a687e2a2331c1488c53238d5a4c8a9d0c0352741598e3029538ab0f1d04ac3555d8e0a5572a10c14f28414f9e3a493e6a5070e8c941554380d2550ab1dd63b1ffd589e31885f4a2f744247a2848721d13dde8a98f7708f645ea3ffc7ff07b1449e11c9126ab7712147a24c939926589c66f4c93992656eab30cc8b191e141c643565fa2ca44dc20f914ea2cb10642129164acbb3dbc8b9847b229518a631486b2acb70ff49465567aace3372967d2cf076d22de2bd88b710d5596623b8f66acaf15bc2ba8cd4acab2ef45e1838d16b9576e8c2915f08463bbaab3d567167d4b363dd92cd0d794b5696a96309d9f576c7674e77a5aa4bb2736ce6d083639da96ad2d52c5d51ee051947aaca7018490f4fe580b601747f25651892e1dbab27c6030bfa416ab26c5ff0c0a182c8ae564ba09611e481f56498096448ab23c53f0a6a052c28055078f76541ab22d0e91d8610a48835583ab063a9ab21cecd225e10a488856419f26057480a52438962490ab1fd1c30331021e45d8035010d57f636a95fcac7b00f474353c3aa8e4f0ab1dc7bb2595074e11981d2a5b71ef496d92eeac7314a492356378ad632b2b1ac23706aa58c226bc10f09ad58ce7ff86452595575e32286bea7872c84aeb8c8e9b83068c2b58dc096932d249e18b3cac631ef41df54858c165212b17c7bd0d79475e8eb922c9ecb10747b2562da7862d2458b52d18f764b42adccc612b722c42b15c23f2c531efc2df922f25d11ae63de86b8ac4f33442848b40ac4b4b5497655bbab762cf2aefc4452bbe112a56dcb910a2a2b6ab11c3cd0796111ab10c3cd0796110a5d9c731034615c42a64b7597660e3c1cd8b7497672ecc1c68c3aac3f11ec87c561d8ae616f2b0dc8b30b2d4b665418ab4a293086411080b523851e963d387a50ce60a94aea80ab04513d5e101836c922708f496c41139eae044c4898489090a452296cc0c10aea4b62b0cc39d1569585e8ad9270ac2b018413540c38a1e030a541ca83150a0e5454f541f8d0e507ab09c2110b954a5e94b85f497130e441c98b88ac230e641c98c1eabd31ee4af4560f808603520eac11f03a92a0e1c7839b150558362928194ac17140429d5609846e08b454256078cd61a7a5c0c569170142967db90a50602402ab02c23f0b7d580e0d8839f0705580634c85f4a5c71efc97140ef81de16f29cbc529272d57fe1a98b0cabfb045426d554b8b0a1dba53fca7f15660d4c53b4a7f869e0d4453f4efd861e3bf25dcc34317714f6e9ed954b15654f6e1a893daaaa355442e755fb8086025aafcc7b1246957de36f8ac8abeb0e641cb8a90abe7090c2e7490f84620e5c48753c382b22d249e1851719152f962848be497c714542878be2abe3100403a546b802251aaaf7c211067957b67dc95eb862e43720e9c1a103a557a63d68c7098270e4460955d5815e5752af3c53f220557963dc83baabc7407c18190b2a247042c0954f4f9e9e448c23d911299df33bcaf295e31699579628a850f19d1578e2838b46abc318c420a55df87fa14e2aeecf97060a40228b0c7b70f7231b27dac3031f69243e3dc890e9de33bc48b08423231156ae2d495aaa17f)) (q (ReplayFast.packedGroup 6 0x3ec67c983031f611a6e34d86950be90cd619a956298731e3436b4c1da22212147a64bb18df61f043954b73983a2ec45b9839b18712ec61c68bb0aeb707b48f9575988f243e2ba9c7c52be52bfe57f83452ea559360a7974c88d3038c2345649ac9a592481885f9205d1a260208688aeaf1c448295755963a0e4c582575386862c6257fcaff069e2fcaba8c1eb2b495cd6b9a8f72ae9f10542f38472ae9b1be427e44d1848a173a201c3cd0806053c27e84d10be95d2e3879018ae931f0c2c785c6ae8f0324689572d820e5cb2234c4690979514679581c71f291246248945087c70fa41f183e69147052c37c852b09f9139e119856b0b7912b6375850f027a1a9c06f84ad1146139aabec7052af936b62148dad0eb15b162a895fca93f527ca2448d387260b5c9dc88d32759531e3e185caa94f1884a53546780b6519a262c05d07921f2c3e484c528810036243800d217947ae33a855708e140cea3f82a9070523fe36684da828315640ed8598801b5d1c0068faf08ea59c2006d033078a5d1c240848908ea105c8678faf21924afca3285f70bc2185486894c72002187c865824b001a1b14866843b1d66342cb62881b102e23648f5400d89c2187c1e2870f0d8a23fc006800907f621dc3e5887511aa235c46581410dc940ce23a97472e9240cc2fc84171f5e430c95f842f0c2a4334800870f2cc6207c40d88d511b2193c343891eae9359c47d75033a1a210c486148ff8d8a187c30084e10e1e132444b889511b223fc8195747823211d4ba2cdbb11395d0e2a884da9f530c0c18a83191f515b5e299971a946309140a4835714615a7e37d969ead974bac0785495827652541a656a5845e03049a852158d524854934568b871a4bbab0bc34925a952a6b0b91ee971352a4b8848ed8d1a5b5c4764b6996ee2e245b4536181a607e299bc497257d4cae43088910d4e037c99b80df10c2217c3fd88f701e65a9405b867d094547f62d8936091631ebc8fe488f8bc21a7a100c44f0e7606a4995854f1162080444784ac86d306841b444f789ee105295bc007025e04c40ba92b681ef0114b6540f181e2080407b47178f6a217442f890911ee5a2c38b480f875a04ec407574181be50929bbc567089e153e2de93770a9d4f7e1c692ef03424f7ab9fc78106d9507e3d7941eae7b1bec395573b8a2616fa965c6a90f764b2cb4945538aa61352b9cd5fd24e15cde21d937e96670d441a78b32a5834b0481f55c9ab92581ab9ad14f090e4642b99c66f08e15cc6587834517d95cbe32986590be95cb63cb8382ac3f3d14b0f90e8ae57127cae684a6ae53121c8255727a31645cc2408f6e8bdf2cac655850f1965178e2f785e30d3d5c962f385df0cbd5c8e37d833aae431e641c1571fa6de07cab8ec52f2e3702540cb43eb80a618541f55719a892481c40c9662ae2f00dc0e280c6ae2b001c0229317025e076c8ef5713846e08ec53e56af8a2a1edcb5757118cca1a32b87cb97196a15dc657570d849e02743e44ca180a63282b29c24d2ca55c2e2d885b308625c0ab84c4e12881388636284ca8ba7184ca2842699c42174c2e882690535388612e8e2110321754903829aa6ab17fc685935529a93886710825ca45f5a4c9179630ae0f06cc121858703ed13ae28c851f027a13aa733ce6706063992b82c0d3094d5c0e316840caddb1f0c2c285c6837706ecb76570182965bfe1208192add314fc29c83fd2dd15bf604a844aadf747bcafe91a2adf30a3422556e9add212fab7bc2ab29c15bd61d3931f282a11742d056f3837a1d341c156f1809a0ffc8f641d5869e07528f3c6f90a4e479ab4cc7910f1e5a62b77c3fd272e1e7c25c56ed836e00aab75c21b0966158aad6d6670df256b29b9d37307755a1eb4385f48d97030436556e984421402b73c21b0ac55b963a08562a72712e425d879927254c7e0de931eadc71d143a485f4adc301448f656df802e009c0954d138026344ab6ec7c50b8d5b6e43a83f6adb31f0c2e356cd88aa5b342bd54838df21c8a43dd48310f512be25984aeadaf208cb3156d580d210d4b69c045030a025ab68c6652445343e68783f688af16ac2d38456898f169c2d486c5098d5b2602196c89133169c2d486c50af62264263457b8b4e16942bd40a7814e477cafd52c38b4e16a436292c3118d15ee3ad857aa5874b0c26356cf915221da22ac5ab0b4e198c22a43f78b5616a41fb4457813e115ab66d21311695b2e085802aa52f0f2c1ef9296ad9302a406a56c7a40e028414e81a50f9159d62ca967488b7198c22d56c59032342a50fc62100b6219c50f91d327a55b0e2959684aae308fcab856c1a8fe12f2b5fc3b30df61ea231fc0b30c7d5af603996bead7709142e4559f8df21c928d2d1a504e53eaeb5d831906063eaa84bd0972136108c751556bad7a55acacf56bf8c6e1042b5ece9f1d2a106c74b56bb9f1a0c147fe56b9a6b60baab5bca4b0dbe291ab5ac1a328351b3636886cd0f515ace65a86df19655ac691d874b0cf20e12963c0e1258d475e3df91d6ad5f218446293fcad5b183432f56ab8f7a475e11f91d6ad531bdc37a85f4a3eb1ef43ef91f528315a9e1df820910ba20049e856018ee21a4cb0056a58d4e1af2a06c23b28195a8e37d835b28254b1611d80df0f7a1a9c96256a18dd6143c38b569f86b64c1ab4ec565122d) (q (ReplayFast.packedGroup 6 0x28bc93889cb0dda1f7646786a91371080650c8a430402288c51a8a3b0e76169c53683ab148e25bc1e683cf0ace16dc46287dd282e23423eec6eb0dda26ec3ee8956840329b444686a7040228d2446ca6314b622344df52678d4e1ab44df4985879a0f4437586ed1309080651d85670401483690694d4a4af0f0409f4f0181823dc2772cedb1dca106c7804dc1823e37027bdc61f24ad38be1cc835110c9299609e8e2e949f08f49334a0f84c64b1a4e8c3952549255e1e683d112ad26ee1e683d1135e49c44dd4985949e49c44e8496f8a0625bc4c28a650a065aec51d8a2f0a0e291c5178505130a140c5074853ab1a214a507d4fb140d28263538e76930b283c517496f879a0f4427d82112b461e3c1e585cf12de1104148844292df26142818f7b2eea28244b754bd848207cc10c8194a82f1a8425c514386ba5b5a7a8c7b3281929965328f510aca505a88ec7bd0d7d3d462818a65141e52f47a850ab848a450a7a8ca65141e281c285966b148d283e50789750a1a281a507ca0f148e140c8554a0f8a1e25d2504ca090a2a283a532ca2f14ca140c88e8a2e94cb140c7bd89751ea2145451d49858a065dd44c285130a2e29924c2c5031ef65dd44bc8511130953ee04a9622a97b0254b10546990163702a0bca3b0a0a281c28189f1047e290c93288c3238e0f2c1e689b912a61aa406e941729f54c9e3e292d2a2871f0c2e7513b81ae12ea899d469186942ae1e583cd21553d462819775079a0f4427d95a31ef62614108878f1ea2173c532511dab461e3c1e683d12a9e13ea514c6a9145143ee0d193cea157197422050938df61c9a7e1c231034607427bdc3cd07a25dda7bbc21f0f513da637d83388be35e3414185f0965f06c41bf4a69a23a106c89945f18be25e541e583cd2b25246630594bc8be317c45978f691eee461c89d89190ace28d248cd13b123229a4a0087c52d6d29a6534856d14b124661d289189eef411418a8f69165e07c41e5979322253da62f883cb079e5972597c5f108ea009400c899d01aa0f2c1e78f5b165e11d41e889f1072e3da43b683a7263e167a7b4c3cb079e3d3a7adcf7b2f22450c2408f5a965f3ddc7b4914308fe3d6a2f8ca19165e41147e183a507125e3403b9093149625d42f8912506824c9c4f85093979a5e341e683d10be205dc27d8a4b147628bc1cf895313e2278411e86df284e291c1ad89ca9f87411401480190262281c4ce8fc312ea0254bc64fc38796047ca428fc28be30c3c2f8802907960f3c85590eb05de3eb41b0837110ce481c84950ab860642aa849d0fb24da424a597d0452f325e340148019061e0c6486f8b2f1f795e6618a9044af2f009400c80d4af2b0a44bc6579188f25e42bc9c68920413da623b84851ed15e462438f68af1b0f2c1e695d32f19287e50f8758af1f0c0c866578dac42281a714c21b1c513d2e7a58084af171e5c3c68726ac2b189cb0a57898e4a5e1e3cb8770911b159c44654d78b12535abc2c69d09395b961e783d12dc95e0e06e9781847a03ca9eac23d27aa16f2bbfc58529ad5df629b86810a015dee11e92ccac471974b114957928e49c44ab4a6daef629943dd8a6caef71ed43db8a62aef3401417c9016a9af0f3c1e894d6aeef052c27d57758df2568ab19c5112c65315e1228c56ad5f14b4ba453af81a612929bbc2450b9944ee0d993aea26b456476d85e3884644ea115c99d045628ec48c92ff26ee0f2c1e7849f0bc508ae11589f09c530f341e786a10d4e1304511422b8456086c4a9891926ee06cc51a81b113c21cec0ce8e29226a292a9bbc3cb079e12940898a18a26b19f43df823d079a0f3c34e8a191486159c9bb8a2309821a849664e29871e38a248cc22b036628d40d889e1226a28ec4a989b914861f7448c55e5a6e24cbc9ac5135845602dc0d889e112a627c489a92ff1496290c1c79424a26b03744dc4f518a2a14247a88a470df228ba892c3cd07a204ec09e82c69ea3140c28495a3145d38a61e583cf0ad23d4488a912508f6127c50c42c7939649c4517422b8052006411581fb2eee07e2115c22b14960b1c1cc89f0858f08ac0148019058e28ec12181f7025e315cb5b42c78456292c9d78a3507960f3c2b482c7226a38a448cc0d314310b1e3d885690e6219f4163876320462464187886310ca27c2115c77704561d0cbbc93ea845717c4bba8777148e00a41e683d113c20bbc115824103ee07e416391a7030e05cc9ba84fb147628bc283835713960b5c85a9003862a400a115d7750eee291c014801912ea04bc1a981fb03ee0b1c11582432ed227c44a98a3b2d5e5792bbad3af146a17c401480192eea272c176928313c21cec16b977b12ea04bc1a281f7048627c451d838b10ca4f769ee922aaef70b5c1e88241114627c462b8a2f06860e2c51d86f31eae2192bbac7c10be200a4bba82ef0e864fac3ba9779856a00a400c8f6b03f65dde120812eaeeb00a400c92af025e07dc10883592e455dce99a967103e94df61ad937caee31a1c966576f84824fbaacec2412b395db62888c60837f005400981df037d5dae451915b255d5da618a831705fe3e1abb3c7690eca1ea2bb2c39f25695d8e19e97618c661c14a2f575f846615ac925575d8ace15d45ce4e39890e11ec71c559b8f8214dc395466b8cd619b43d45563ab82566a344c60b0d11) (ReplayFast.packedGroup 6 0x95c0ce837f01fe1aa44f18939071e270452589d29383291c421c6df14d503fe12c8257033a0dfc103820510b249344f787b314ca0a3c14689b5075e0b4c16888cf0c4a2e6464386f30dd61bbc1cc80ff05c20d8c75693d329923262170c9c1148e279207fc25904a63a4c7fd93d310860d8c07f82e0993300cc371825c990f25545178a509733216412c8257033a0dfc42782552afa321c492894917322512643c25904aa55f442c8257033a0dfc4278a2f13a6278c49c8b99871e292a517c85f11ee21843fd89b504a6095cb178a2f269d29b639787310e6656da532c25904a6469a531c859249a21841d780dd0476240c192820c94b7090c2c88a588d930db4364836e94b31f142e64a4b936a0964129824904aa095c16b90851ff6418485c836d1d5a0a641328d0b00665b1c40c4a4784b209541ac8f6894872184448935c947700eca254a3584b2095412b838106fe1e5cab94a2f8cfa02dc16446c985321b22514c14b2d850d9635f8077064718ec149432186ca0c84191920094470e249884a1b84760f2a50cc0df28192826800901305ee3e42012c23b0f7a0092503c23b2c6127c6abe853a93c316448d748b1916226544d6898f0d0e275611d8a089163030411789d50d4e037cba088b113fd2756515933313d9272e1c78c349387408c18190b6937f096412b83a1254126f612c8257073e2cba4ddc575267d26e6b9f83288ec706f43b147dd8fba4ffa4d8c4ed25f126be2848a64934b07b40549312933b327c5c885711931261697c9761260d0e8e1d181f692fb18842ff864a92f31e7c3c8872292eb1bdc31c4971991230846488c8711a62fe24b7c2bd03ed254eae9893f92a624fc20c8ee092cf03549898043121925861cc8b9892b715dc48b495785520e1a313c6272ca5254e76b893f8842109c89b4929806a2482446c233046208bc557476384b2095c3a6838681df08cc2ba80c101dd1c862bb87628ac7158c2ae87410b4117c600c822101c603940cc80f703290f361cc839717490f2e3de94fc8783183434f402980523b2421191168053107420d8ed0804b384cb18401f8102503200cc93f12de17c4012892900320f0401483cb079a25d4948818f2b160a2ca0e4019927e105c4b785f1003e00640ac8025012e24a2012c3c1004a0f2c1e680771cbe1c84446841d21d124fe4b785f1004a24fc2968a06927f28ec4b785f1148600941e583cd140e14cc4ad844500ee254c4ab893e92b71974012495394861eec1e0896f224a45fa4a3c42321c924ce1468e5e925325bcbc683c1004a0f2c1e68e5f0e423b0a446c3c1079a43ca227cec108363b1a1e7c41d085243da1e0c02512de0f2c1e6895313e217c422785310782298c11f89bf12c24ffc4619629238e1f7c03b8967125227521e0c9f112de1ef44ad823f1ffe230c47b83cf12660f0435f43cf92b625bc4a989f1047e3ffc46188f7238e58a43de844f004a0f2c1e683cf07821afc35086a9111a130406b80f500ee259c4d78929ad3e09d413d892887830f044a9863b12de256c4f8823f2c520f2c1e6827904ea24a6183956a87830094227969f12de256c4f8823f2c520e247ff83c112ce26bc4a38929027e0e2c4e14967868627c24adc96f0be2009422785311475113e4a98417003e006404b895b0c76113c4b3897d13e2254c1e583cd127e47d471f82851df9256eb3d8953940e00944a9853329f5254e012865d07960f34222844f12a625e403b844f127e25f44abc23d12de0f341e787bb2d26230c4a191c712e244ec07a4953804a19741e583cd0a5a11023d6c6a90f59250e06f8db6926310a484e47dda3921f7a3d6c26305a5113e1a789f084031bec19e4025ad6e009410096b7004a535c22787ad146a26742b58a3a8f5b113c523896f133a28ec95689f08b6f00d47a542018b2a0802227d6b70fba00960128a1887a3191496542c78f861732115c7970ee500965238a430f6a0b1c525802513c20f444dc83a3038208ac2c98a3b12de15942db893124ae254a1e8c2c714960f441e7802513c24c7c51a8475079626742b783a1089e28ec2cc82330f5a5e5c08947ad948619f415692cd1c52501a227c2c714961f0c4ce802513c21d0c1e883cf263e28d40148019079a1dc415682c1280e086c25d8a23089e44847b381c502623f2a163c3d1079e00944f0931f146a0b1c52387ad1286290c39885a713720ebc354936a92871a1c5214933a4ce28a44d846cb8f1a1732012d6b7004a0f448e086cb13391f363e680848d970094b72819d29ae5dfc5238a3b1432254c3db8913071a27c2100c3cb079e1a749d74025946a0804012801925fe1f7436580d5143226742b78f0112a51b2e10087dd1266286c499820125fe26944998565146a291c4f8838d0f7206a44f886cb12c124ce2b282010fba4bfc51a8a47079a0f3c3da82c712661a8435384b914450b1e52383cd07a20b1a499ca190e76169c1d580250796006446888cf10fa23c498589b901aa48f4a1747dd87960f3c2c797848403290c100847514da1d441d58a4712de0f043ee893314b226142d289bd12b61aa411e9693259622f4968863d0c821cde46787370e7248623eeca3b14da1f744a942c78dd61bb4163488d8d52250a3eec73b0b4e0eac523896f2d2622f444686eb0fb922364b79693117a169c52383cd07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x49a433f86850f76169403088930ffa03d4079805b125a1fb2030c9b501ba1aa411e9201026620fc16992690cfe1a143dd85a5075e09249708de9078e028c03086e908461fb49b88def0fea15a43aa88cf10261bc4377864c8dd326d441f926925c2028c1e38de901ba1aa416986210cfe1a1411e92010f7616941d782491286495c20f85690eaa517440988d111021ba48fb47ed90aa03fc1c489b5075e0924017949f28961ccc3f588d12d8e1b22099c67f047a23143fd8891280603d4079802f25c2027c099470b8d0a1aa411e920101ba1eec2d283af10c2216446287fb249a5a4c2de80f501e649a41698755005e10ac04e86210e16233a312c9b5147e1aa41dc823d240203743dd85a501fe0e241d79321186e509499f962b25d22564342875510c2216442f88cf0ff6493447b86250fbe49a46db802f08560274385c70b0fd90ee64da8a3f0d5203fc1c483af0492258c1dc80dd127a22c4512893713ea299c2d587bd186e509411d8c352d061a1c33f886110b21fec448924d0fbe4b846f4926905a648bc017805b013e297c0638945041922c649e89b50772037451f89630d5203fc1c483af125e26544c788b10b561ef461b9425047630d4b41899310c221643fd8891249a1f7c9708de924d20b4c995922f005e297c2c1949f041a06a44cf492f927a28fc1dc896301fe0e7c985894d125e27ba4a6c9b501ba1aa407f8389145627fc51087bd186e509461a8481148524be3d789b501ba1aa407f8389075e092461b9425186a1a1c342867f10c221644ee8a11125e1fec448924d109e1ccc2d587df25c249a416988cf005e016c04f80c70d922516b6387ea927b258c07f8945127a0e944ca494581fe0e944d0493d936a0ee406e8a3f12c61aa407f83892626263c3de8c37284a30d433e80b710c22244970844d0902264c2c784a28773258c51f80ff1282253c4ae83b9074a25921dcc94b0f5e26d435483b910c2217c44888f726ba58bc226867d0d0e25342c880d309450ee607f838904b209541dc93f106820d0c49e929f12893b1e32594430109258e0e0896294bf04ec09e864c824708f42d289b501ba03fc1c483af125a27b44ed86ad0ec626fc4f989ff034615ac9e687b114da048c8be46238ec626fc52f4123abf222f492f975f0cc6233c37186dd1d8e114c091811d0c46594a991d35d26464d64963842128ba222444087e910ea522c2849228a6270e9407f496392c60964129889ca61709640138253002e2f34097889c9f673c040c9465780e23eca328c6570ca217d291fc0c1247d4b260de874d282a13641c14a1b86a2286a956d13b03e90e8e0d883a2a54b090494981f2a4d70c147fd526781ca00aa92fc1a30466153a92bc23d24d513e627c928d0dfa0bb2927c21300c6491a1bcc379074d492e3a08770a48b1ebc34393caa47b1e7c3c88724a45f03d4079805d005e027c0429501018d48062b99770a3eb08d404092c92bad209e1d281fa8c9f0144a1c464d904e58522e8c64f0ba219326afc0311abd1a6e31894288033006434d40f7803203da8e2c0192e5d470e00c9600a3830064b43517f80325b8a0ddc0190375452600c971ea27700649b7513780325a3a892c0192d51447600c9324a1ef0064b1f50b980324522703c0191c0d427600c9346a10b00649c0477980321de27efc01924bd3dde00c92449ecf00648e24f018032470a0a9c01902a500ae00c802a8beb00642fa4c95848a32524dcc85d10b2212c42789b89da3246ca588da49d8f0964129825506323f7a756c027002e04ba4afc25904aa257c4e24e93873e04a23c4c789094138fe10e8f769c5308ec1df49cb8f66272a6dbc6a92239326611c973a990f08fc9174b998a4e5a6a061c7b901851b463df960489ef18cc27b45538da2154a518c52f146129963a0950294c3181c9fc4a4b847e5c4a51ac5232b59174e24685d289a714c4b5141b7836e134a517c7bf2c9d11a63578468944f08cc92540c386aa030a0eac23703a9243e1a8890e82d30d3c0b4484d875a21324f1c0e52be127063dc94cc92930d4ca934789894e162c239432b8656217207fc95113de28fc11d80ff0f110b86926890281ff27bc1c589ef04b2095c07f92a1136a25244f1823b0d5228bcb18835106860b824b5c3550a2a475a4b1c027002e04c23c4d2ed0f1226d24afd29f12d52566974924f05a525564ed81a1131d24e62b28776924b1aa473b48398d521eec93488390d79210e43083b681ff26d4532834101fe27fc53789650d521ef411d893881ff29944f780ff047608dc49e835d12a903fe4f787b314ca0d0412c8257077e03fc39787830e660e044f18a2f129103fe4f787b314ca0d041df80ff06ba210c49289558dbe258a421c9b50d52210a492ca2f10851e263548a2e81ff27bc3d98a6506820efc42c89b501fe1e2449286a9068224e651783be924b27044e94789936a096412a895f128a1aa4abe8a35148e25544a495ab12c503fe4f787b314ca0d041df80ff10c20a3c1468789127224f44928859109e218440589ef14ca0a3c1468399149625243b189bd12b22504505c571279d24e61df8a2f136a03741df8861075e25ec09d820d1a3216942d48a2714c22944a0696970102282a3c4c9b5075e1e24354895f12f6037409d820c81ff216442789ef14ca0a3c14689b504b2) (ReplayFast.packedGroup 6 0x82c0ce83870e5e009c4f981a3131d009e10387af136a1aa407f8389075e17cc01394f910b2233c37982d9133e29349908a5709b628d216cc7af136a1aa407f8389034623cc14cc9b527ae1aa406e80ff07124c5461b940d005e527a124c0ff071226d44e289cf131253e49eb83db10c2241c43e92f6841726f43b1806105be25444f789b50d5203fc1c494f904161e1c531420b81fe0e24a7c885d109626d43548e7f04ce216443093d70f5e037412482990416169c194899f126a4c5461b92db281a1a1416c429984761ebc4da86a901ba0ebc10688cf0276050c3988a4d12ee267c37c852b06ba4c84a098a5680c30d9416f806112a203fc1c489b5075e29ac4eb86a905320c944f2876314ba169c4fc89bf0f7a53e4538885914c6547a192c29906ca01844eb8a6b05be254400082d7136a1aa407f8389057e0af44fc87bd29f239fc42c89b9109e082c19293b92856297453883a513520f6c50e845d0b12128a1edc7bd01fe0e244da80c126290a664da806114d61aa41b289d712760b7c4a880dd000203fc1c48203040e067414c89f90f7a53e49eb8e7f10ba216442f8267109623dc1fd8a5307b6279416b81a1065226a437386f1074a4e5c5388a0d28324c5461b940d058a1a1c03f84538fd6512a1fdc9b5075e096412b86f3119e56f4397838713c90a664da86a913ae24ec07f8389057a27e41af94f927ae39fc42e826704ca212c14c89e507b71d8c4de8a5d034626a214cc0a1040626d412c825304920b5c0d2829906523fe479a86f10c1200e490f436580c2291c52242df80c2096412a834105be3da494f8981069e27e216fc2df13de26d4354834112a203fc1c4825304aa08ec3de92ed10c2217c3fd88f706ca1f7a16fc9f70686274a16dc6f90e4d0186030834106a20d1c1a9895e85b3016c017809d0cca0b7c79082d905b6487a16fc82b23c21f5416f88ca8773342c01988191042206c8e987e7052f2364790831d1d8d018607f83b9057a0afc147828d0e0e254400084a904b2094c36f86e107f6114c7408e45233a018451f864513de26d435481590a0603fc1c4825904a6179400b8c871cfe016c04287e10fd21f2c43887db07b6395c7d5842f27d2322a030c70d0dc21b6c38380ff04b209541af957d00c20e841d2829713ee25ec52880c313450a5e281863d145a25cc03c8235136a03741d785a9027a0a5c4aa898f023e4e6a14bc23501fe0e244da82492b524f5c062892713160a5c14c811b243d0186383806088a7140c07f838904b2009c12a80170232061c094835f074a55f44ff8a5514de261c11d87bd08a304f406243fb84a60fec824870f20890fee37086df04b2095c181845108a60fec845870f2111114e79e870f1e75114686c870f21ad0ee637086df077203fc12c8253057e0af48098303215e3cd41fdc00d2da2598a1dcc25904a6095c84183031fd9070e0d18a0a826755f41af412388ba128a051c0dd24ad018652486df1489000607f8389136a0ebc51f86a9077216943dd80610246037411e80a3000230dca12933f2c564ba44ac848910c2216442f87fb249a23dc3ef92691b6e00bc02d86650bf21884215868d11c623ac472920723a61f9c3f888d928923c84042944b0c9606841909494814708f406e87bb0b4a1aa4449888b10821ff445e88f124d20b4c07a80f32d2616f4a1786bf00b600bc24486650bf210ac34688e311d6481c8e987e70fe251247908085289606844074001947e018409189ed077208f44da87bb0b4a1aa49708de901464d7c00092cd25a2151c2a484e4800326d42bf845108a60f1c06e824900024af492b8def1b8e22f4017805d0bf2187c456868d2432238c39a96c7098a1532000c9b50afe08f42b585470a9200049b88133238e230c7ff4001878e08f44da80dd0f76169435480ff07120ebc00092cb1ffe250c2fc88bd005e0174926884f119e527c36482d280030fc43dd85a5136a1aa41d7825904aa140c00086bf242e23ec47886e709c63464926813503860b4a000c5f90c3e107c43c88e311d623943e587f111b2512c32580010a0e0fea2bfc453047a03743dd86a924d2579441f924d118a1fec47885bd09ce03d4a1786bf005e17e470744e58a060fc44da86a9075e096412a948f0d7a4dac47d86e709c6346409a81c3864a0cfc27f89cc826708f44da80dd0f76169435483af26e220443fa936d09ca493446782d3064a1932051c123147e01844f692e1077226d43dd86a9026620fc47d9269285e1afc2fc80a308fa12046f74133936a27b411e80dd0ff603cc07a87bb118a16f4b4985a5075e4b846f4809f08fe108409984e5041a070c2bf88b52426116ca2e883882670374354813311e2493493482d328ba480c91441338d5250bc35f845b24065102091c94b00c225944a783b9136a28fc35480ff07124cfc974823f1cee218442c885f1122493447b935d26b236dc23e85f9262625042b580a3a8ba484c8f4406192a20ee451f8625047a1eec4da806126a2037435486bd11f61fec07a802f11e2493444880ff071245f49689201264627b2030c9ed136a0374030857724ae1aa49e688bd249a0b4c02d884f047a1eec46286850b4a03fc1c483af246a0f1453688d1024606843644061936a1aa411e920101ba1eec4f6813325e226d406e86a9047a4804099883f05a6)) (q (ReplayFast.packedGroup 6 0x87c72481ef02321524028952d0262042469e8dd92e1602621ebc879043e3924112821711e6064c0f786e9112615241eb84e500a204c40848de087af21e410f8e4903de046444983890a920f5c2d685b10b5e366c18d84e1108e332c6669469173513961f887870dde21e410f8e49044a085c0c981ef0232191c27246ef8f2616b42d887a10e46111cb3044e587e216bc2d6821f1c92166c3a88879071215242d8879b1bae1bbc27286092742332c6668b9b10da068c46a975f0f6e1b92323c5af0b5a21e410f8e49044a085c0c981ef0b3211d42cd8751113e056442a8109288a09f43238d33115a388a323d47d0f0e22d43238cfd115a351a45acd071b6636a402e93a109c2248443385d529c9191e3c388d11a2e386c45a86470de11ba647988790a92087c72485ad0b5e37946ce88eb1ae207bc0848599288a04c423a8d510022014404c883f1c5a1e1c3744907843e4aec72448f3851a2152475c3191b39239618c8d9691a3121ca4248ad884e1a2243cc8ad10f20a3c42a48b5806652ca43cc5491baa21e46c283191aca042410f8e49013251146a148ad90f222b2458c75d124122b618a8d969127130ca7a854690f30a0442ac3d71be920ee08493448a930bfc2a4457d8842204a2a4c2d50a920f5c181857d056e36022bec3030af91cd600893a48afb0a046cb454987ae37b42a482811b09151653a834314ed0f5e1eb828507ae0c442a243d7843e39242d685af10f2224c41d8109061e15f41858d8503de2154948812d0b3204c4682815908ea00b4028805d1b121cd41eb48559126087c724830f061636140f7883b02120d043c987a110a9219602280951971215642a8727044a16b42d8821710c920ee17c883a90f321e4449c30f0622356a43cc21f1c920d043d0822504c60cf417c85ad0b5e0c3c6be830b276a36140f783a10b3521966498131008a066242ac30f1b3921062078d1a907f16c42d9883890770c3c6be48398c5a1052409c4e10de251d4a1d4811868a2fc23c3c7871a52107470e47fd808a04a23f6c957074d1e6e1818d0c8f0f108420c8d168ec7327c2718b288eab108469147358afa341420e8d888e6316c42d997028de3138491446e9a90a38722a4c303062a37522a3c5af0b62151ca7785491add116e22d800b1c411b9e33292188d7b1b143638d9b2a1e35f2271c5090a26325a10fc7930f36159410f84e30edd087e10f86bd2a41138e34e84e28d7b087c2d685af0d7a538c5cf46bd8b5a16bc6c846ada7ba0eda02cc0590f9918962858ccc89cb1b0c36286c72516378a228c23708a1087e272838909c615942d685b1042e087c2d7862519aa332c06993c1074a07d46158c5b19b6046411f9427180a16b42d78cd50f7e08fc2d88ccb0b6632fc11287a10d5a0cf4a4883591676324c22846ad84c62f6407086ad12b11896272838909c615943c985ad042e087c3d086bd0dd21bc406993c103ea30cc631862506820d4467387270a0658aa312cc630b62334c3df873b047e189460682250f42219442c884f24560b5419d86e7067d1c2e2838ce68de30e9427246e9874a338235ec4e50712138c2b285ad0b62085c10f8569199a034c9e081f5185a317435e88d3180e1ba43738df48ddf378c2708dd88dd308942d687a1067e0b54915884f10b21b7c9f88cdf2d3e2cf2373c119065a09f49f980991a6e0c0c69e46bd8b6616b466082250f420d041a18c0706760cf416a826317b648ac41d92c689cb138c2b28217043e4d82271c5650f361e4c271877309c9138e27183a509c91896379834305ae3d5c1dd4623966631441a98b0e89cb13942d685af0a9b1534657457fa4b232aa2a6ccb50ad232b22a4c3191b35151e6da8d5b06063582271c4e50b5e138c27cd637172d13962728e3308ee386427c84e51c6611fca2c8d4e89cb53ac27244f989ca395423e8e3289cb16bc2d992532a2a139471184891a8d139624184851aad138e2d68b9f0b5a16bcb2b8cae898b136c39e877287f70bbc19f43db87d20f9c00885dd08210d962c894108653034c0fd4325abba0c647da42df8d221a5c89241d58f6615e406081d485b32bac28a8bde85334834a20424989f2053c27d420b83fa4c7a0d4c85f11ee1ebc3549321285e1c2c35f41238e5e0e1a030c4131cbd017e2b9933e804f3c7c1818f34800328fc00087bd13dd00064f7802706c203fc4da82bd057e1aa4030836505be254406e800107120ebc11d94f91cfe218442c885f109e23dc1058249074e0a6449589d90e66081c4e38123139e169c0d4820d2856017c37186c8853303fc013836112a20b7c03082bf071253e442c884f041609241d3885f11ee0af400082d727720a6450a8a330247162c091429981fe0e244da8259285e003498a424981fe0e944cc420b85be03fc1c494f910b2213c4a88361057e0d940e083db074e1f044e481a101fe0e2416b93b906da1cbc3b78a150b1228ca013c0ff004e0e844ef41438e825502013c9b50d5201841b282df12a2037407f8389075e096412b802713fe27644f3823b0f7a53e44de862310c221644d685a70346298c10688cf0276050c397898714aa0e1c1ae852b2d2220ca013c9b505be254407f83890f5e009c4ed83a729f2070442f88f70532081e3d78687285d009e030836505be254400084a904b2095c3b189bd0492) (q (ReplayFast.packedGroup 6 0x12c3cd4965933a2594ae88b949a5301c40a584149a4f410465947478e8e5052691d04502be3e4263dc50918f5346ea8c90289a2f017402d906e8c4f0f143134d0d9e9212048da4d078b32492c2d04d05a1c63d0424390da9a0331f46418b8b0aee33f663e933f1879275e18789d694bf1c0c98d4a5194be2942665c05119912b3e0d08a268e971b7c5674403a662100ca10474783fa1d32328c74b0e8e19425f3caef17c62f9a531c3870e8e298a65fcb87068e2d82651c79f0f221c9a64dc7470e96471233dc7970cf52e062bb8b808cf719ec3814c97821a26023a6c74d24b53106335874e9857118425e4c0d98921b7c6234c05a5462cfa5fec09908252fc602791cb0ac5294e3b38a52971f1e5c1ba833a96533fe41828f88961f14a4b804a7194e239b42148f6494eb3bfc8ab8429232929c67aa8f5f084639aa124c1fd049120464088b169293327c4a48ca28e0347f438085f481df08140774949965225245fe49a1934231ba4bbcfb112ee5682537ca6f204e107c8174a6f884a106481d4a6d95921b7c5634a6b988a020458b4a67847229da531c74b0be9297e7858e6302c239ca52ecfdb1f8e10a47454a578942162ca8e4a558a6e1f04acf410f821e49fa529c76b0b6529467858e68949b07a42e18246949309040fa4a4799be339c2bb8ba2948b1a6c2084a439d86441c21190f28e071c0c37f85f48ceb19d42d94a3fa24e32623dbc7b50f6e326a519cf631eb2106c7b94a2da0a640ac20d903694573a6c8298429205528967d58e8108523912510c3031e7121463538850909b068c426427d84fa311250ec71b0e3e16ca508cbeb068e311a506c0ab01cd282e12081f293ff27fc88b841f221927fe20c8425223d27e670a8d110852382a4fbd111225e106c88d49f5a2e244fc76f841b1dd124c684b89f512623a924fac41b083a3aa24f9d1250e49274e0ba8181045100a601489d3221927beac08f4493db1a3c8bc49e78df61c922b1c5630b3127961318daf04523d9c3d449df8f821dc24eec21b042607da4edc7970f1a1c924ecc1e703ba08a24ebc3111f21274e88f84291d95273e18c8fb6939b446c766841d222127268928646831306240bb8228938f05e40c58228938b44ec11449bf821200aa4deca7b023e2a224d6cf770edd26a6780920a93472a6455d834b155126861a38bf0933f06ec2af4999843a08540fa455ba2fe156a330c201067a18ac32f44cb8bb21984265854108e52656a0a947e93275b3c28c40b1816202b43c9498faf1e41124c5c37306f60b224c4c3191f75261e7e88319208926063bc82ec92f7092c126824f1fce0a9c82f48cd8a1a33b2441c67508e5150e8bf856088b7180433183c70a861b1446685db11061f4c22d44658376119405a497786323ec24b9c301061a0bd47d743019f720c0485449658aee15a45c741b98372258e0da802a92bf1c9c37a82ec928b012c0b8817d107e251406a81d70dd12576058847092af597cac949558a26475a4a8c2132659253e1d98149045125367d4926b1f151d2623387492dce13024a5c37122b52516000883f0096427406a49438f8616142e549418f86163c2e5493d848a052cb06493b8c16559249bc06f00d608a249ac21b24a246dc35784be925f17ec8e6492da53e557426c492b804204ba493c1d70451241e27e9273029e04ba47fc6f90a561c9a479c0af045105be118834f02dd23ae1ae819691cb11bc23686750abd22d637c85270e55195e32b88b502c6057c7c448b59d22058473d4657ac823a6a04cc0990cad1a6e04c869a913f0264b5c489b8132558a335c0990cd5224e04c88fe90f70264bb7487981325d9a19ac099066921de04c92b690e70264439485581323c6a053c099014d211e04c971489af026426b4841813238d241fc0992b811b3604c86cc901b0264a2347a9813246923d0c0992d7d1e6e04c93168f2702648ef478781324a023bcc09926b51d5604c93e48e6302649f7410f8132043a377c09921091ba604c92308d7b02643bc464781323f7a003c099000d16ce04c87a88453026411445b184620e349b992a68b5f09047f881948b5b449439345498132195c20845478f8a148ca4144e5a43a0f521ebc50519a109f662085091619089632a85f4843f1b14162421781a6165a04cc855050221e442a821f1c92026413e80fd83de4e6204ccd97044a03f404c86e90b5a16c410b83d70e62138632e8c9287af0c646b342178132085c374422590f2026448340fd813221e410f8e4901fa4aec2a340fd8dd223cc3aa86e9013203f410bc7930b5a16c43d08723192503f604c8879043e392495d82170dd21bc407e88550632089213ec8e51ad9085e04c8879043e392495d80fd11e60c6430482171a01089613e8d5c842f00cc43d40fd81321ba44498879043e392435e8d9b09c2085c43b87d3099203f495d8d5a842f1ba44798d050842224c6cd88550de25c246bb827d1c9d026643c821f1c92089410b88f3032607bc08c81590dd2224c42a85ad0b5e166c2cc875108ea0f5c27285490212511409880110dde16cc3238d8d013234da2d9c5b10b66105c21388408c8f191c3628d2710062032377cd471c22026641f80988c8f18247d6886d11aa1b943878e4f107e09f468d88031b55152637488f30a9235f43cd8dd71136109c40144e590f2) (ReplayFast.packedGroup 6 0x32741a88c448c93016c310864896c72d8c1a58b92a41b4f9c26685f4a41702ac4e95203848a59f28fecf770ee147de04c82290a92038c0154c0f813208a4055802a934326841a18351181d44d67808074a1eb1c0c9834c51aa361a2a5f6c0cf01923c0494448f397da3142068c0ab11e5032e06880cb1e0143ae0848840928f2d041a88b10866f0dcc19b444f93ea29c4244848722690f3e4a383cf089d3b1676290f521d52bf6b158afca12f0074073810c97d71bdc84b4af795ee2c341a28beaa3d30ffc2038536a2171d743af910a8cef0df433b51e1ade6165a890d111224211e48984d119a221d746984edbaaba14da75fc4871db52c9e75f8351164d43d620e90f4a3bf57d4b0c8a849d7f57fc6234947a1de251c75f51cd8cca52e28dac0ad08e1469671492eb269d02d611080b4a32b02b41144d97a32a365c58b519586a60d3c63750ffa7d65384b3744ef89de586a873c5a11229295e52b84a69b2f0d445a7447788ee439c2418d9688ef43c4885847721fd319601a80411d212c4e5a8851116ad09f613e8c650a261414589517d96962d442838b568c9349ec3245175a95a56928b8c0cf019236aa873d0ed08fa439a8abc83f01a93a0e18c8e829b032e5c5958cb31896309c08f8d80a2931b3426a4ffd85f23ff28a0d0a706064032760c2a10be9366e7608d9b1d7d44fe3029224a26f462c7b78489230d44ce884910509123d126f6cded21d1307e86d948520152dd65ba8c1ea24f1ef4b52511f890243e23a7c2ef129919de33b874ea23b143c5cd506fa0de42a27d6c0510f3534de7d68d369da710ac769510d842a088c0cc50fd842649f2872c62d17f9437e3548958a1b31c0c19e50978df2104a845c5570ff140de74d8423206d422636095fc99eb0144b084ced99ea143c6765085862a4372837c30320253b0621384191d813ec635492d09f5b0c3c1859020939f273c8054d37a02a0c5486f4cb7821a0bba58fccb7163d33ce69b90e898ef58c41df87e319e5307e7d88c1f072a31da65bc417196d34e61cc8ce097170e9c833859a96ef320c61e839b17152da65bb8b691a72318a624cfad0825310e6248c450ad2310a833c74d05525bca82fc42520913d9661f8c9107362e32754c989203d375e6eb8f651d51410633583c09e7f3cfc796502bacae2e7a813cc5918c2143c58850058d8e40027efc6a90d4e2d6a786cc4b073232d2338c67123820ffc7864fc7865e0dcc1144fb785fe3c724a6d769129925864b08c53073a2dea4b0c39712c13ed63ad90569f632dd45c34fad8ff21a6a7b2c4852cb13d5e1ff845f0be938d610c8e3483d307a40ef82288cf71e7c33d4f55ae7214e27a4c2ef2b5e21026c8c02b021b04346c84a6f800e04ba516ca6f14593cf63e2973c9e5f1e8c3ca87249e3717fc9ab825c9e1b19c42354f0ba72217b4ba14d338222043469982ea9dff19c42384eeda0525ca47924e8b9d164112774c7c10e4919d6590811f171919c633886749d97133cba64db19b622c82763c11f02d53aa67ac847f228133e617f8315200125f667c897c963f2c7c63e4ea582161ff2745d48522951e9625d84b9042608843d24dfd8bba524a69fcd3f090e37f2737c0411cdd39e6797800d20cd2e562ba8b949c2332345908bcb17f2384461f4dd38f821dca178c37b1ba60bc265bcb1f196e2cc2739cb2b0a2632ba6a1c03b1a8539be01c803d1e1939b63cb878d0e45395e31f96f328fd395625f8e078f3e1e6436b8e068c4f027433286269c9f08540f94e499c0e12fa71fc7031b55223e2f6888e9c6b08440f943fb82920fea2f8c2130be1384611b8e10814f02940534e3381fe452264bc223192d38b630297109c4715b49224e21a26e5a526b3c6d31acd387602695448e931abc3a447458926269227bc07109ed06de3a281b68127154424585df08e200842f084da811b024c0468e1b800200aa70cc22f226538463549616814f006c0534e0f849e5b1a062c23701891c863d88720866b0ecc19a4d8584824e726b6cd6d1b0a2e7a4f6c47513d937d692a918a9bdb5d648844de584824a644d449d793ae507268dcd1b208905a63d981689b8f06849e74db59b6a0e646e34de3862a0bfc8024de1867655347b34dd981fe42745054dd7a2ea3dc423d914c9bab57645c34dc7873a2e0a6dacbad072e31c21e6c3cd18c60e745bf4db38daa557c8ad4dabaa9a44726d4c35318c136761a8834f16812c9e1a78b26942328441a195b297db0d441a38bec9b371084872481190222bf61a7834315f92bde1a1834f15ed365e23c90fc9b2304441144d8d8a0e32ba312c62519bd36266c483970722306a6c4cb8307162dc26c2c57919c136063dc85b09afb3384616838f18b9319658b850d18c932de2868cb69aef5db461f415382a613f26b8c513162135be6b78e6f08f239e26b7c48708f63bb26b6c5b527ea5c3a63dc5b52cc20f5e28883d6965b15cc6314b1f963e14142898b2c963f31ec58f47018e0216ca6b3c37505d531060d9821d1c7e06c46204d65a2623d3424391109ac31a6c5fe4d5d80a24e526adc4491a52064a1c0c4231d3106ee0dd855c816b086405a8f66836b0e140da89810701355e2bb8b8c9aa3312cb158cae9a9f32bc27cd75d09f1351e2128e4a9a8700fc7834d3da5823c9269bd5bb220934ce1d88228933b)))) (q (q (ReplayFast.packedGroup 6 0x57a43d887bb19ed3056071926696f72dec1c88c1496d70e2c5b54c1d96ee54dc2c9422b8f1e08aa4f8d0b903251da64f8835e80330a3415f82bb1b020064a9f828f062a3b3a262ce151c82109c2128d2e82d30c54ab540199b0230740b484c5057e03fc33e8c41051e1da43e297530e461bd437b80191a9d1da61af84d10ed21cb2620c2bb057e2ddc620835d02e6360460e8169098a378c39682bf01fe0ab415d86990d3a1a4c3b490232cc2351c96395b12769408e69984fc9bc70ab415d82bf1bc6164a620c169057e0ab415d8b77188204b2786c5a11d0a30ca70cd2c7165d360615f82bb055a05a42c98b77258e4e6269ec74f0325307660e8169055a0aec15f8b7718834b1c2c94c33830e282a60ec28f051a4454225495d836e0ba23b2c1730451164e67c95e282d3164c0b4828d057e0ab4147876504ee0d641ab859f2786573a3b2c7650b2605a433e83590e5a1a749ba8d4e8ecb0a3c2c98169051a0d041ac835718651d3e0f281db0451164e1ac85928d6730f41cc8c828b2705a42c983570a75164e38283b3098a1d3c2e0866b0a4a148c2e1815502d20a3c18e828d055a0aec15f82c104ee55f46f185010d66102420385930eca01543968e3310f30f34b2147658b8603fc9cc892b021216442c381db2e6647dc34f888f005a17dca9b83610e5a55a4ac1825d1032481c8e9926d12ba3b548a38f2120e5164e15f874f057613142c9902a8d67170433585c3243a1acc3969643079a16440f9888f18811d3e0b4835906ae14fa359c76510f21a6c359416982d219c22cfd57d1bc6468a0b4c3590a06105c262828d05760afc1608277051e0d5c22292510a42170c2e08f0d02d216448a2976525fe223c3a74169882e0ecc2628565057e03fc15682bb058219f41a0894d06620cbc69e83cd14da167c81183ff00321de425b8229033a30746308b4119ce05a45d14c1d8dbe2d0c76c8ba518c61ed408f8e188b3f167c6fe96b3003a04348cc8c1c9a7b0ecc33582bb057e25342b280ff05821a6434e876510f21a6c60b86b309620b946c08d3d062a3072786d399125616442c392ff2e664a9478683151a7924ae009892aa4a311141d985392afa05541fe921d16ed492e310922f80b60ee630483b8a43b4e640f2810903b604bcadf8228a24f18ac43c4eeb922e35da708caad15120e345504d4f971a30fc6468c791796449c55c4c1d9a7a1a24888495da2ee10a477544c5851a0ab415f867d051e13144ae8c1d06b20d7473693eb1ba6112c7088bfb1d9d30764ae84c523e6307416082bf12ba46bc8dd81fb098a0a3c14682bb1a9e0904092835710f607e4174922f17f64872917c69d0d2646dc6eb924b18f1353e60e84c5051e0a341a08c3292bb1314147828d055a0aec15f8c1d12ba0d641ae8e6d025a374c1e6894d1d9e49446a7495d983a1314147828d055a0aec15f92ab0d321a743498b77068204b40bf94c701fe48bc92c95cf12ba378c92b83d6a5570f34767872ca4b348bc925ccf91d9d487676792a498672d24ae78c8b187e32346438ab8983b1314338c28f2df11316147828d055a0afc1608341222a07ec0c3867118660d6438f871b258e131412185cc898b0afc1568b2f058246ec15d853713861314280921d17f63074b21924aa43b140c15f82c10d3a4aac966925923d24872262c1fb021613142768bfb1cbe3074925d24b203d30ce0fd81870a7e090c7b592ff17f6590c3964671857e0b0488a81fb0a060a3c13b828d055a0aec1a0841718660d6438f871b0a5a4b1c5978445256e0afc16086990d3a1dcc95592590f3a1cf43388dd6a59b03fc34c8f770ee54b1e9da8bf525831b4c9f54c33882e07ec0c3834106be30cc1218f6b25fe4ade5fd92a5a2221a2480f4c3383f6140c29c957d0212378c0978c3324e2004c1fe972b2b9a375c92c5023a0461b7c6308ce3158e275466252919ece0cfa945c2bf25030aec5bb51d18f864dda8a4c4ed2291445615d82bf20574e645bb4d4f9eca353a811cc6319ca331c4ea8ac89a9f353c6488b8d0ae232226a7d0230d124452619d1d1244d2fee5fd8c63071630ca27cc4f92056353a93ec569191149ee65a8c4b071e309a92fcc5d24be0e2c9b48c2ca4af052c27e878f24ad34e669c8c5ca4d7468c64944c5a5561312620d5c9188115760d9855ca4b349646574d6d9ada5c3a92fcc5d072e2e7a92dc743113d49666588c4b190e2af292bc7970f3e1c0292ac1f9035e4272929cbf505da05140c94de39bc657f264bcbf5192e064a1ebc3d72cc1378ea70915a9387378c4e15251a9c24f22925d48522213a3e17f8e8ea48b281c06096caa46b0c5c7ca523185d656bc44f511da23a2e8a2cfc88f2462167a418c8312c29417e82f9028a16b00ec7924d479a8e400e17f90029a8f42d418190209a671e5c3cf87a30e01257670a8d471c8119be337895c8c4b34cc17643d787ae1892918d4e105dd48be6458c79187e4b8c5c64d019a023382385ccd30e163382754c4752e6616646eb4b7796ee3aa2680cc07199a30b44698cd496ef0c5418b8f9091372ddc68041e783ce077444d4a5f8bba179c2f4953714bd20a64148edf091239aa5f6cbed254948a60f7929aa44b48941a8834318153d2e01a805b1e9548965f7834718c1487e10d82271ac14876a748dd6990330f41a88c80a42f) (ReplayFast.packedGroup 6 0x465a75ac489090e4562758ceb11d69431697c8292a06f17ec9964ebb8bf6180482d4ea19d760c0c7504eb19d6255e421090369d6b3ad474b90529d6b16041818eb50846431281bd03b0606431a758c41f085616041818eb09d2f0c0c86a47178c8a1c5a2c0d0370856107c74b41c7838e1602996c70f0dc94c96215901ca6471e743b8410d845204340575303853e3c02946c6b52ac1175e40088a12606175cab74a679496299a76aca4b1daa08d45574ed59496299c58b4b818f6216fa5a2cb81168939ae76f8ed5090239aa124d28d04914c6e2fe83d4a62f351c5fa8328965b31745968c4aa5573c9418c8f1094cf08f45334981a55626022b6cce10ada3352989c1d902514c2e55691d7158529ce5398ad8a60b275c18782f92a6e4002853c303214d3ade74e83031d6d3cee75a83031d353c9e79d83031e4d4bde15f8d3281df03bc48952f1868a2fda4b1c37f2996258a975c1250d794ba6ba39220a5b320e422149c98d2627221ffc3ff1c914ade0568e48a2c7197439450ffa2c63bcc823935523193b2e2b3857319b5116e23e845a8d1f4f8c4e742f18d1e43fa057c0af05e126fe2da8c40829f053c765478184b226fa364c7810d910c861d58320880717842014a3f8a2628fa4f2c25513c9470e07f91c2a5171a8c3528816a50f0c3c86d52818dfa4a3a90fc2931bf61122200c4011855445688a85e1250947e64e7950b234d46564e78bf5234d421606995a48803100495b4f8985063e2231cc26f0c7140961408b769f7b305425e4f8b98c2475c66f4f89850a1112337c66f232a5cca7b3c3572cf93d1ea9b8bf5029221ea786c27904f63d1a71bc711125d1af61318daf0d7935762818832939f273c187830b06223e2a4e7c9cf062a0c5c7c44d33836a2a4260ec091011600aa60bc78f1a652a4615d88b391660c2c187901e95074a1c5d18c6119be26ec65948b3a10a404a447c23d2b31209613d955c8cd71f0c9694613809e1e6a2e9c65504de0a4a24ac4451bf60a4a246c10d05d10ca67de8315062e3e4a0dac0010032184c16082bf036a19ac12185d3091a12544f09677065246ec0fc8051286e4e5489d842f04ee01d2381c52d2ea519ae15f82bb0cd62dda34ad2d915062a9c1c68a908cd7006434a8495091a19ac1608d5c8d2b19ac98280188cdb2d54570839b163119ae0da82bb057e00642e98495192a04b45bb45d380320aec15f8613257e2dda2cfc84b069913be11387a7097907ce109921e836b006430982bf057606d48f6805116ed06d615f82bb16ee06d400c82bb057e01448158592836b0afc940801903e60f840da82ad057e13bc0848131025e0d6c96344ef8032184c0da800103e61a548928495055a0aec15f82c109de2cbc1478f671cda1b5c60e44ef836a0d7409641f3836a00649758613111e4afc908801503e60d6417641b5836a4a2a199c3ff0d6212e20f9c2bf057625320dac019036a0f8434a80010c2613bc0c380190c2600040da869507c213bc0c181f3057e0b04199879f0f320a3c7b38449182e409436b43338032184c00081b50d2a0f84277817302fe07cc97587c705760afc1608333235e21ec0fc8e370b2513be1af82770e050cce15682bf02620424083837f051e2da48969185148d06d697587c7055a0aec15f80190c26581c34f888f25d206d44a692f105d506d633683b1104a4bc40da41f3a5d61f1c00c85d3057e0b0424a952b2cca19b419985a11d0a3c340f98539042a13bc3354333a5d6006424a9665111e1f1c2e9866d2a56125415682bf058247e42d08e850b2e00540f98a0b116608541af927f0cd60ccc2cf52f187660cc433552eb857e4bac9404fbd9f7a0c6481052eb8d3a4ba6a948018897712f425d86b108254226844915a9e1f4d547874e639cca0c647315185a2561c3c8974f799ef207d28afd15f006e00f4792515f9f2200e47885115a9e206cc88a51139dde410c8af935523094096084812f026205fc1ab93c105d13d9e028864f0216060c0bf818723da04c422481f9204a06cc20294f08e071c0c7b34a698dfa241a4ffc9ff14d2444a0f1c1e303b21ba2970c0450306025a968c0152ab516762fe859ca59b0cc41ba85b2a56f305425f52ab87620ba293ecd132246054a615c02b182a30aa1bcc3a707620de292ac2130b9d05a60b480288837106c758437984520de42d9511da4fa07ea5f3cfbf1faa10a47444be586063aba5ddc38d17752f8e1c68c5e95e3447456e451597ce2f8c28a8af097c72f9c5f18be48417082c175502385ca408a3d2d47f0f4944d603680e682673d5409950b3a26a00aa7d7cfaf1f760c148594233846616fa812c0ff24aa3612803d00705fe409228ac5070a2a2bb2948c52f088d49f6097810703f149b601a803f1cf52fa65f48bf7071a2d9a933d27d192149663a787349b1b32cc6c68caaa4af0324067802aa4a303240678241213a3eca90ed2f9234637ea8ccc38b1779451e60c839116fd445694294f10bd2150a839c4ed09b140ae0c3950a9f5f0bfc18b8fae826704cc29c5023a9964a426a2cd451e413f7e10d821303e53d9e495812f1ece042419f4de3ab9e378c212842b1dad378e8a784271de937561d88b6897ab1a9c3548b7d1fbe0e6c5ea4d81ab8a3752585d75507160e645854d4fa25e3b3480f9355223512c625884449883)) (q (ReplayFast.packedGroup 6 0x49c14f825980021bbc87b41f3824e049406581b10762090400081ef056a07cc70c978b070607f41768a690e52328c1738c1508021cc4872814704b21302173c1ef1c32049c120800101564c0c39840aba1fa02ac94e42b5824e049406581b107620904000969f2372253c49b8c15141a09fc93a93ea83e707bc09381250196090400082b5182a1cc478094cb03de0ec417692c7194617a42f086cf016607ca15ac00103de0ec417882b505da4b1c65185e90bc21b3c0f9c64703e50ad6ba991e083e707f4176837d0d9e504c73e40cb83620ec400085310a56032c0f98125024e274c60a82b503de478417884d9263e165c3e09369241601acb4f8a08856b00040f9812503620ec44e98127182a09041cf8f6b0d7a5a7c17382b50f3256bc5fa838285cf1e341558384856b0e7c4c082ab165d07ce065852b0a6206c4120839f2eca07dc8f084d903e60bc498f85970e864da415a89de83e70004120839f25325d940678f0110f614ac0d881f7019614c48f084d90a663054173878903e65bdc2cb41f383621f042c687432d6207ca3c4c7910f321ac425a91c31cf9032e12080010f124eec39880cb2ec94eee3c4839f27751e2629981b107620904000818502ea061c092812713a63054a1081ed2846482c068806b05420ab43c48ca119ea0a4aa11c001073e061c9f58c9b13b5508612093c083e707cc25c5313820e4c4a75ecebd20d1486e01c94869b23199490d920e84b30964a4080b31b21504601c897ca7f311d46dd4e9382123a4c9da511fa23e3d129c2c78f066226025bdc7bd07520d2c3769423140d152e2fc863d0a952db65bd839707162db28e2d1c513b5455e05b829505911f6e1098221032919ee0c0817522ad02d605a867b067912b6a6a94a10fb65104256948aa64701140c291228f1717fc211805d0f15473e04e91cf0fde4c8a46dc09d11ae237c46d92070fe24c8e4739449018e0e54b884f55a2b655f26d4d48520252ec61d281e7116657b4a9991b08e0b140cb7d8c9283cf2a449fb83a503ce2c043e0978883cf0ecc5488e1f074a4bfc5d893230a7e14e48f781550e0a55740a893850b2a16343118f5507fa079c4f68da8a70b0e945488776a6474fdc973c7c113cd36a613a82c897634fdc5d889469b3b4b9c9344947928e36746d4528396924112548ce1f00320e9454851bfa5a24e1270fd2f7074a1ddcb3a93f9257e177c028967103b607946dd941105924fdc07f8e1f0442089c05591bf250604243c08c0f0dde01ac224902b0525387e1d287772cea4fe495f85dd2ce2076c6dd94110592387c9b693f7097a46cc111932302e2274c6948448a6474fe41d291b3020a4f828d9c7770e9e46cc99153f9874a59d49fc5417abfa2532a08d6751b760e943bb81ed28030e945bb53ff81fe1f04329865923f94fe66dd8b76a7ef0e94142828f11654fd614282c8a7e7180c15841ad824a06b29f7ca4b077d4f963c797869c9f08747275011a02211e480d53e39692579a9eec7432aad3de67bc81faa7a313cc6b053cf98960e2c61353c985720a4a9d7c76f275e4f229e5d66d06bd4f264ed876ea75f1cfc39e91c4a74b00e4a319538a0c3512c9b297109fc73f8c1819060a73b01140ca52dd8e265d2a96cc1fd282a4f2210fc3c9043d495696c92548e6f32dc177802125391ad638b8a068a971ad439b43679186082496e41ab827a14349e8410181ba1aa48fa40a186aa1ed4375850f0d52037411a83af027a16a4b1a93d710ba218442c880111420834467816d27ee02842a5810106ce01e403e81aaa7231594b4052558a420ff4b4c9255097d4d4e11a80810a2e1ee41aa96a728194b5696a88610ff62244a8b80f2a5b30ff43c8879f0a425542739d2d9089538e67398c789aab199414e42b180760ac49a94d439cde350a626d6251b6d2cc6626834f1661352671c8d551a9143b680b891921d94316a1e90c4a703161ca0053758b660cc444f5373812e550c9e1853b1c811e2e019878aa417049c0928257005644ec905537183de47ca038c4f500e14a7603180e69dcf01a49704419884e1064773503b991a30fc64289d51571073e11780c1039d3a7e2c0903b1d3d2b6e56d8b928107020c93c94d498731e3c61c4f3f890a3cfa92dc05b1fcd490e36f8cde90af1e1494e46318f824db492d89de89331264b2841578c62490a038c07102ad10b632295d710ae10b281dc421207540e682b8423207113c637c8dc8821f13c408746778ef219dc2d9426b8c4209aa9b7d09d03291d960ec8764a3c34a0c8f0536d8f221e643b8536b86e212325f2d48517c94d8610d95d52d8123b630288eca6b71d0c9abc7c30ee14d5634d84129827109c2128e9e96d7304c1cb8b6a9cd7592c8144d6f9ade39aa9a8c6051d751dae3b587c69d7b016c75e4ea98b323aa448a53478e86277a346c6650d194d1677e906ea6635ce48f7532d97fe32cc1a58c4a8337181c0cd50b7a1c20be485b51fba22244bc7669071143e4372504ca0905d947761a88c5ca32f5574b4f8534a2b3305c28050d58c0e17ec300915c9827304c5bc468d8c021a348fd91dc9d1f0c54747502f9bc650f44a94c1186860d446084f8182960652504d5af130125ce4b98a089efb0f3c187956a9ebf3a54215902e9ea734347a94eb59d6a3d7c7c084831ef93ad675a915d090a) (q (ReplayFast.packedGroup 6 0x98c1d883b3052636ec97e937916022da46f544998f2a0a2410a85cf087210ec6d7826309320adc149449987661e5410a95090b9d08b6116916114e511f6245847c863f0224047802a85f736bc6bd831f1afd0a263058e4b09320a3414488df0eb2340c18c8cfe851312643ac8289051a0bec15f8d3085f71d6446f8499051a340c17d82890c1638544689663098a208407e886f14c234aa17dc49911be1d6417d8379051a33ea24ccdf111be24844588e150932364c01d8daf2272206c46c94711c820614a574a1f8cca23b24fcc5fd2711248630583b31e5e2c0246fc2b705111d6614482b70932385430594970512392c03b88b11b5e10a4310805b07660afc3ac8da3090e36b4a2185b68eb310a44688e5085130a243ac80191be11d663ac834111bd22c630594b48eb30aec144c759051222c415c8d3b05f252fa458cd9305f60de418a8d408eb3182c1d8875928fe0a9c49088b11b460c5470648b19c2a02dc6a4803b11620c544fc9484916336846c78d831a0610a433188b092431d64153828d11bd1d6605b82c9050602dc1648e150076182c30387950f3a1dc41e18daf049a34fc24387591a5e342468886210cca1a34490921919fe131468a86c30d8a50fc6924759890e00ec1d887591b9e382c3ae906103822da23acc487007636bc3ac8a1f10d60a046f591cf1b7134fe05b82c90c0e1e543ce8771076239846988e0d1ba210a404e8b690382393c15894b71bce0be41408d3e8c17449c147860b04b6237a305ce15224e182c020825d104221bc8a2910b1222352a8a2c2bf1ca1449e1428d92a21702dc1bc828505f5438696893e09bb3066c21c8eba986709046198dd9013211226afc05b1abe1c3c8704d5f8856357a870d279125d027e2408663013e498c9b29716a1b308c46c340838846017404150b188723282811c6631f41395e2458e569eef49dca7981052e450b4e35482d29e170d0c16b831a943b0d646b38a1c9dab4a6c6e44d439ee6122423a8d431faa01448c692bf0c2a412418a912f03de4764181800c9a8711d46dd94d088fb024c9088013002a3c2a237c0ad182a11ba232c46508fa350c12d847529a607b4a56944488fb45dc23e918c9a8745dc23c8d43229d16362c695fc9a8711d46dd90489a270a0c0cb4967829620fc4b34b959a260352232cb951ee5008e0118464880717b420146738ce618a21edc42f07b525161bc8944814f0de40534cbd8f8632f269cc79f270906b60a281ac83cf0d040f34a6787a6350a493ced5022316d453340af822202ba447c1e106f2249a1b1c23f111d0c861b1832098ef48b463b4c0f81fe408a52fd6df24f917ce92f8d3884af095c607446580361192201c5f3080517ae2f58a5e9dcf03fc8fe483190620fe273ec58f2ce532f63a0954a95330d0c54c4cbb86ba1ca264ec4750b6d314e02891ca88d711c495b846a844b196c112422d845a08bc1188a76870341241c09034963f46a42fa826f05d91f9e12b941528fe06ea380c6971eee1c023dbc4fd09f618cc20846ef846e0e5c967816e8d6301243f3440b812a5bfa203c033007a3a221f6c7b7193a1efc6234333866617741f684ef080e1ac425c840b0c5a0ccc00c87292da6275a203c4ef0d6212e4205862d06660a3420385a32bf5101e35884b90c5a13bc14684070b47275c0c28728880f0ccc2ee86b109720a34377944f22f218b427784070c664b446298b1f06661ac425c84070c5a18ccacd84bd0bd247a493f92752dd639f42d14c538f8a1c92627cc4f0f7a1ecc65e4c4f989e1ebc6294c01a8625e02377c5dd07da1282277c4ef0d6212f411084b9080e18b431b833309520a343778637057e179c2ee85eb21b220162f491948ddf179c2ee85eb21b217a437782bd23291bbe1f6853507ae46248b9904522963dbc8c5803b100a11622a1cc4f19760d2c60044ef8bba0ccc35884b9081612f407182210426086c31b84ef0bd617a42f385431dce4f1437790d9030a427408491950b9e42ac77cc78d0fd9150e14689d6893b06cc22e849d0a86128cb78939293b30a3449e4805900a22224aec42b294e49e4a3340a98152000402196c921623c044ec400f85ba003a105c5a10b36122c0fe820b263e257264fd1691df2108c8c94b95890245da2bccb950af215cc5c84b95972a327a32fc60d2572197c8938dfca16357eca36806300ca27626eac21b236e12ea60ed45120ad126e24d8a6986f2488402581ed0cf65d1a434c21b042607d214bc86710e221a48e987e9052d28360f687768cd319a41bf4a09a1b60be485848df87620ecc347437985720de405b84999b260a241818ddc86f3088c3ce87a7044e1e5410a87a311be467ca5684991baa0de470148dfa96e07ac0698dbb0b251f9e21d8096853b088c3d18e4119262d2421984fe8007235c46f92070fce0a7400180848f9f05643eb8d1e8f13442c870875b21c51af63e78f208cd30ec4107821b0362184a260c26f21e9100601d866886fb0904b3442f180024942173ccb5195a309c5ff88d3195505de12080010122022c0bb81e9255907ce12080011416451460e926e819709040f980cb06ba065415ac24100020e7cbb29299019e3c020f9c35d024e049406581b1076209040f98259056a1e4c052839f235d0ad615a80cb23720e7c70c42b584820ec40d880cb024a) (ReplayFast.packedGroup 6 0x1d4419fc22d025a32848f68c3f171a280c6108b21191a281400a834f108232149ef8e45064a1b1c2fd86e6822f0404000858f0f86105c08b91ed002a1a743b78dcb135a1d0c4209379042209bca0241178b1e1f0c34e876f1cfa359c15b92ff025a2272080c58f0f86178434b86150ede1d0c6b488830d2e163c3bb87c30ede045c1c4929b02860f7c97f8c2b06820d6413b8357067e0b5411687430e5e1ab45508b1118c2317c0808bc295430edc42c884f154230c49a98b06954348ac1b681a117391ab63a18ac1155a1ab4550402597862f745e9802515290cfe19f87692c2530ae6b4861513ad0f9613c8d62822f35a434b858f0f861dbc3a187770712372c94d81430c2a0f941ef860f0bc2177400092ff057a171c9bb85cd094608b410782110426220c6158547022e2c9c16a8c85987e32243568c20985714ec1ac89da91070bac44e4117910612fc68a8409022e30aa441c8830036008420888930a0121465fc8c8f187e32146448c8d18421bb43dc88509ad34bfca07812c9ac7524404b4d61823e3eea6acd4e728be179c1998dcd0966271a4b3cf31090e41fa011c02312cd1c060118700943b008c50e4c33804630ca0c4c023031129be0118a6e84b3008c12c4177804605da054c0230151197e011865e8163008c058467b804619ea0f1c02303c5034601180d09a97008c9e8473780461cda318c0230c61352601193749a83008c9aa4d3f80463f1a69ec02324151d9601187649a77008c7d64d3180464daa087c023021d2676011899c8c27008c3094677804619da697c0231a791236011848c9a57008c9664d25804648c2086c0230219272601189c88cdf008c3374d1f8046496268ac02322911d3e011874e9a23008c87542578046095a684c02323ed31260118c489a07008c8204cb7804632da67fc02321c933ee0118efe83d3008c0f44bfd80463582529c02314a52fde0118bfc93a7008c4e949c78046271a522c023148924de01189368a93008c2a440998046026234dc0230d35227e011889e9127008c4494877804621da439c02310e521560118854908f008c42344d78046135a420c023108120fe011883e901b008c40647a980461ea23cdc0230f352eee01191fe8f27008c3c9478780461e1a3bcc0230ef11d5601187548dd3008c37446478046191a003c023000d16ce01185b28453008c1144b899b622cf42868ccc96fb10ac8c04b679b4e3c4c6bc8cda8e131c249464b5b80ba16da50fd56b14e224c450f89f48d9b008cad786cc95f3008c7a48021212d2b6e3028b88955708d49a04a738d4e47d2523c0132409271602291d8933308ec35380df25aa281a490d10521fe1c448c648df804652240738a6e90af58cc322885691b708bc1188aaa91630d0c57c47cf869e5cc23d3c023048227123d1c11f16551e76b8684528f2b00541718de08eb30d847ae46bd81be03745ad8bbb16f9182e0008de48bff090471945cb80461e3c3cb879f070a43aa270cdfb23464ac2030c41700c103ce99780f2898b183c908449980a232e21dcc30705e60c247c343b187620e741cb8bf687632d841cc8b6686f30ea41d78bc2866f00e4302906085f7014402584a6853b086419b428987424d6a113cc4b18c61a1c62f4223809e4ed408481312a1609049df421da5ba5d5c80a42158c421af2011c2fb043a008c1dc83b1053a0a2411187a7044e1e8cb3896e11e5e122c2ee84bd098a526c10a81852646582a10ac29d044e1e9c14480232ce2122c25e96e10bba1314a4d83b907623cbc1118795042a1e8c72085cf09fe0f5a10ec02309320ee417d81ef1165008e10a821d00460de44b7899886f30ec41dc87950f461c943ca82150b9a1e543ce8289053a0de4262804919921dbc01183b1148e13842e587111ae9172e18884e1804612641dc8d7f0632358a262c3b107721264a5a4379804635cc1dc8df909320c346cf4023877212640118d9f061e37e2011c02305120a743ca879d19961dbc1dc83b11e5e014424c8daf04c608543d1829306f2172c0c2932326e50de61dc83b1053a3cbc52394c51bed008e1dc83b106f212646d78263042a08740fc82a905260a2414e96e10bca17841dc83b11e5e59c402883790446089c3d190e1179a061472083d7011213f484e8023251d126614e8ca105110ee614083b8887b00cc215897c8773364c18c83031ad252dc6ee43b395b64ce4a618ade87630bec14e8cf505110beea578289053a32846c9429d853a0a041d98d92853b0ee41bc83b10512088c3ca82150f460bec21d843d0e4a065414e42fb87660ee41bc8417051236bc24c843108720a1472086571a06362c02d8d59010a1f843e591d30de258546cc945305f512661dc8daf04c64f221d9c21505120ecc21e83b906f2088c21c81931c821e8c21884ff076213821d9c49904b636bc131829307720de4a3c84171b5e0ecc72585ff12fa1c1c3e7835e8773352c262860b05020a3c6d7805b082e392c6c986210771182e262807707620a2411187a30c1610c421c865d09fe39048868c928c17131403b92f7005e0a246d7826305260adc1538e511be2392c7018dc30bf2182c9fc88da8c1736bc20b8e36898b347c24cc289087a10ec1d887950f460254146872505390ec624c8795051208542e78439087614b496983b32a1208543ca82891b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90426681db2ce2139c67f8de289cf2f34266967112a513361208587067e2f3493784cd09865bfa266c3e728aa0f8c2ee8bf7193d130e0a3902e8813284488143f3848200040b98125024e076c3a78c1506cb0264207433fa9e24c2426b432789fe5ddc940970085b3318c62c8c5b1832234c5f742698296000412096ff1a5e049409381db00da305468487b70bd24a3a0aac587000209040a59247127a04940938847249e30543db928f0bd21bf49d84025804a2bac0aa834f178505560aa8bc282db020411a88c1118620048e3816d04122aaa0aaca95004a2bac11a82d907e60edc42e886110b620043fd887d11de05543e28327179602040d58bd70a4645b40788bd3067e2f3c0608b5d25fe4e041348be0867f0b6429183652e9237fc5ae8a3517c22f642618bb2864f0b640aa8a95004a2bac11a83f3076e216c477886127220094575832716ba0b64296880b152a48fc5e796dd0b0643ec5ec432785b214b43e292ff14b64e045f08bcf04d32f647118bdc82ab00945758a9517b625545e5823507e60edc430880b05b226d497b8409177a0cfc2738bd702aa2f843e083a51c425a743ba4155804a2bac54a89551796139c5eb92f7046a0fcc1db8859109e2184448885d10962114400805f179e034c9728733152a009457582350aca15a45ec84cd026a084411081551fe22edc08c8a6f05ae3c2c0b2802d06da563c1938079034e09a2273c02515d60fcc284962a899b4f9c16c8a95136a149c266968523ce4a5c1f88bd3094a11347b0433f977a009457582d916ba04b408f8dc1067e3eec5ec8565074e1d04b46440997b6009457583f308122d74096811f1f760e844ad8be0881300945758a9517b625545e592f7046a0fcc1db88611122217440082d9073e139c5f0805f179e034c204802515d60b6454a81fb237604644d78bd70a4e5a148f38bdd07e237a45e944e78f824f74204c56525c90fce16c838923320e5c1cc8b5d17c22a449a3402585b20d745ee802517b659ac16c4025952a2f0c2738bb7004a0d0c643402587e62f2c5e182d9136a140c2828bd71452228c1a18025122e10242f8854b16ba0e5c99089bb0ad62f845e78bd90f821a740a1454b829609043d3939d248d139e16c84d317b62f0c16c86fb07e62f2c2738b5d01964664bb5962b0a0a2f5a273c2d9072e4c84b158be10a061f0439343f385b214cc1ae916286f3025422442d997862f741f98bdf152a4bdc1bc82d915d6139c5ed854b17a61ab464389170ae2141c2b28bcf17ae15cc9cb8be1074a4d9a2b8c3f30a962f4c1bc80d3152a2f742738bdb05b22bac97b8bc317be26d464389170a0e15945eb84a709464e5c1ef845f182d152e54a8bdd09ce2f6c5e18bdf06a2321c38794fe89cf0de497f959117c10b665ef8bdd17860d5454a815905b22f6c1bc92ff0dbe2f821bccbc317ba2a5450184e702b20de45ed82d985b2321a1bccb5d1406139c1bc8be117ba2f0c54a8a0710c2217497b823b0a9618ec2b88bcf0b620a2444145b1952a48fc2b78cbd17b115c61f98bdf02025d2428185210bae2f5a1bccbdd17862a54503885904760de45ef87b507e64c84999839b17b62f3c2a585b126562f4c92a8dff17ae2f642d486eb0ae24a349a445b1952a4ccc5e7932117b60e6c11d87b50b0618e45ec85a70e11152e5ee8bc3152a281c42e890917be1ed41f994ff2d422f4c92a8bd689cf2bac5ee8bc3152a280c503885f11ee21644278861118a2d741f992f706f22f7c3da89b3136e16c41ab8bb70dda0e5cac88be10cd62f6c2d292bd09ce4b8c2b28bd9140a2ef40d082d706da1e0c50d854b2c5d28161d0874323421dd22d8cbc3152a281c430880b16ba16c45028be126424ccc1cd8bdb179e5c7464a8583023215947e18bd8940b025497b8a0505122f6a502ca95140e218444888c5190e4af427385030aca15d45ec88330d822f3c97a8a728b6302545e18a95140e218444888c516ba2ef4b2a8a0517c216c45ed8c87257a139c4dd85030aca2f645e7883325ea4b5c539d31917a516c6b8e85b1252928169908bdb2e3a32542d8c1190aca16c2501cbc30d5b0d445ef43f397be2a545e581ff17a6037c1f98aeb14e62f721f9c3f317be2f2c5ed851114050fce0ff8bcb07e62f7a28bc09929b10fce5e18bd3152a2f74012864507e60d049628bd700ee4d0a0ffcbcb17be2a5435685030a2e14442858aeb17b62f5c1228bdd0f6a19145e1823b0b921344855878f17c249cc26181ff179e1a1c35d88fd10c61c4c1df41ff8b2237fc5ae8bd9260207fc5d94a03978626b61a891d68d5b1ab45ee488397862ef4b2a838f25fe2f82356cbc3152a2f2c5ef83510d69133e59e811f173d00ae01584cf133d1a5e1a7834315f518e62b2858326922f6230cced919c50cfe1c88dc686031814911825c822f51047e44101a81e1a742c787c30eee1dbc31c8d670d2e0404b5789470601040634b858f0f861dbc3bb863925fe1d0c0808001135a186439783891b96050c08b84750ea21ab4329833e8d5b2bdc2c787c30ede1ddc6b3830186be0adc1808b288d2f4bfc09646398c72163c3e18101000226b4317929b0b9a0844147833c8c73163c3e18101000226b46e5929b0d2e171c21786388d2f163c3e1876f0eee4bfc3a18101000226b430c872f0712372c0a1811708ea) (ReplayFast.packedGroup 6 0x2ce2037c06f04da04321edd00d090e406a1e0c41309662eea134c2e91b7a0baa0ffcdbf09a907ce2329190821f14cc8b140a9821e0ae405481ff03e6063c4eb410f81522f3429892ff2d662f3405481ff02f25cdc134818f021e07cc297853125fe13347ef82bf22f60c44b13872c84d30a440ffc0a90a622f3497f96b307b609a40f98241015214bc29881ff1ece2f3497f972507825154a5d810f000245e4396893508d646d430888550c4a4d121edcbcd04d202a4297853103fe5c9491d92ff03e60904298852f1ece5c941e09455051e5acc9128dec84d307cc13441ff83e607fc134c5872e0e0af4ace41ff979a4bfc05485310a4a14bc087872d03bf397c0c8952307d1064672f83e32bb5043e97f80a90a6214bc0f9810f0a4a09040c88cff17ee2f342ee83e707b6063c1fd80190682161c2e081ff03be12cc134917903e20a04735831322410fee5f3872c87b702a4292852f021e077c1108bcd03e64a24173c2831ab1077e054852f048214940c8810f0b824bfc2c38099189207cc15a887a832307cc10c8241015214bc08785c10a4a4bfc2c381b1189201a40c88bcd00220fa40ff936103ba077c00c82d985020b220ffc365081a20340d887f8821f02a42978525179a090408781ff07b65dcc1f483e7043606bc0d980110bbe11c425d410f83e602a429785250a622f34120810f02f201a4a2f94e70bce375411481f503ee12cc16184ee83ff07cc0548bcd04820d040bd81ff2b3a106413441ff81520d0412085cd0f221e3c3d585250a5e4be429892ff179a02dc207801d013201b40d881b305ce12f48db85ed07f60b6453691a503fd0b9e054840f0a4a090404c81b303622f3400e83410b9a1e3c3d5852f25f214c497f840d0bd20fec1738268881f02a42978525179a103c20985e71baa09040f9896e84d314bc29285310985043e12085cd0f1a07cc054852f0a4a2f340c889512526051ca9a8ff1221e179c2f484bb021e157c91d41f3815214bc29892ff179a09040ba967103e6076c0eb81b308325aca0f9cbcd015214bcb388127024a061c0c285250a624bfc120800113a630540f9858703de07b41b2846f0ad2427469e80ad27d609a423491788ad3006c49b846d07fe197c23bc2bb052511be05481f303da0494093800113a630545e6852f2ce24bfc29881850b0e59bc1ff84698cbe108672f872c87ff45e4b594269a4f6273463c41f3848202a4292852f04d2179c5fb8001179a049409389d303e614c4b388187030a05d42e697250f1a397c2af8c7907fe106648a866f1bad0ffe15c92eb052509a60008bcd0152049409389d325fe14c42979671030e090423782690b9a1e3cb598dd703d60ae49759171232909a65e680a90a5e049409389d3048214942f48bf7000211bc2f08bcd015214bcb388187030a14c497f82410b9a1a7ca5d878f1cbe31e48bc847725d645c450841f3a50a44542f6846e815302a404a8269032e0a3c0548a31179a09a404a824103e60e7c984848d2e8a112a1bec28f089109a613481f285cf009416c8a6d1c52218442f889111ee0b9c1038cc326be335a173cce51332331a0f9c0a903e6025412f833f05ce4b4a19fc24100024a647d942e78f2207cc12f8261015202545188bcd0482000409282b9257e4dec140883321fa06649238259028e0cfc8d682e91ce612f461c846907fe47020f9c1f32eb60b9a193c23b2cfd0b9e00081f3019e0324780840b015107ce054824105ce4a640f942e7979a02a497b82c90482049cb5d81db012a0c9c90894650bba0b9c1be841901a10df60548bcd0482049cb5d81db012a0c9ca328001186643da193c32701522f3497f92f705924dec31f8f53264e5aca193c0a9179a4bfc97b82c92d76076c04a937b0c7e0c9c1be829f22f249ea1bec1270152090400090f7213a0a3c04c9290864f09040548bcd25ee0b24b5d81db024e48442ee82e7024a4dec2f084db28ca049c0928bcd01524bfc97b8417048228c465d829317ea05cc12b96b3064e0c548278feb20aa40f44099008864f0c9c18a8fb6864f0bfc00642e794621ea2134c1ef2d7505566dd844a81633d4cb5940a984d20a34193842104d24bfc5e6824100020554054822100c6139c0ca81ed03de4274058837d05ce4bfcaf991ad17f50b9ea7382e71e9e34347a991111bfa5ab48b2903a85cf31e414889fe81530c9c13485690a1602a40f880430c1502a613483270ad2142c12081950432282c0aa80a929ce052415a842104d20b9c25fc29112ad0b9e1c483270b0e0df442840a9848209a419385690a1606540a4858702aa108497f8bcd2ea657cc25d8791015212fca2f8dfd056a48948bd82e68ad30004008801b028e1d3c4d4450b8002049c0b887a689cf0904000822100c6038c9b744cd8002023c04487a6898732ac63c8c4b196632c455e850b0d6910861348bcd26fd10660b9829285e3090400082f10192033c04c81d71f650fce20c87d084d309a4193c2410b9109a62c383f3029609a419344198842109420c44218986108420f8edc89873b4c89e43f389ce13345e685692ce2130c1f9893e89872f342b4967109ce090426181988ad3139c26682410b0e0cfc5e696ff24de051c81783e907ce51541f185dd17ee4c948b584211df5133626684e68a130d7439644e7a5fe59ac39644cd979a)) (q (ReplayFast.packedGroup 6 0x332465090e103060614044893d09ce02ac164493fa5a204ba49ec1831e8e469a17bcfbb214a0c3417b8ffa89cf139c2ff4047808e013c0cb493b832e03fca5e804313511fae2158d5e8447042402791d92a164e1c611822287eb00bc3e687c902b21fac1fa490b9a8a242a49ace071f79247e22c8ab919164b9461f4901830e21fa3b6c76d1a6523a609686751f71234e15d876d1165233e0968e251f7122e61b1888d170522de1a0830f2ef1229e09f969291331e3c3cb879f27d6210244bcec5082e50f46cd445d88ba5bba447c3892c55222632e8f3c807f0104936403d807e00f4a6f4885a54604b47dd4883969614145a848818f721ecc67b487f82124f8243ecd3f196d21ee38f87c6838f36ec0e3487385d24b0417648478b660dd442041c7809a071c42381eb10a3164c81588b2838f211c02681c6908f0af45bb481388463f523c8c42f07d60f8c1f385dd07d2004420984ed2ce23f3c18c9042897b1e4425e480f937e16fa406c0d7064d1fde3ad912c8aab326c43941df80b61f32049c1df1cbe06441f483e70126155400a85e12b291f667888fbf090e3f5a2ffc50b0bfd1f468bd8f4521224424874809d27e51ede30293a4898300042ee85e709811ed69cc894c8eeb00ec01a80411cc91c26384830f1d051c2674883111cf51b5628893fc8d631d748c746ad8002130a335c3f10891197e26c955d03f9169602a85a5025918e63e193288c231cd49e24065a5ee0b22031c18500c6019468f460b8c16109c2128f048c1745742158ede8c07304c7af45f18f2e1be46a045e58b6645fc67d45d7a022403206ac04b01aa45d2129c94504a651b22d8c483208d16ae019963c80df01ac03745a9848a253a2d3d153290a41422d2c9d3138e01522c6cae306a22b622bdc50324d515ce6f18df51d1515c68e496928ad32f9cab483132c851546008801b003a0964a444115822a2dea190c1150641146e08a939a8a33045440744ef822a50aa106c1150419137608a87d889ab045446744c7ab963112261c7c1275d0a5e02d8621052d12763a19596892748a49f2447d887659c223dc065278911e609387a688df07ac5064469a02e0c0c85644599916355c6484457984a2cbc7b2440f86b226021fbc7250df60bb2129c25327890f76295812c855f3db405494888517161c0d98287848607d206ac0d502e605fc41f425380ca018c44741c78cf62e5208ac253038e353408a8e17092e01346dd8d95063235ac0f691d908b1045612984c31ca618040e38d4d0b4e0a1c6ca8041051638f408a83dd10ce484c2078e310926154208ac28b1c7a045423c8e3128c217b423a8d52851701042d384c7258654bc23a83191c6226946b5411583da07c46b58e050eba0c146ef86d5022a16347e996c5196a11e47184287838e0ae46a642538986394c0e38d4d1c8e094c70b84830af622e4436893b08d1094e72384c31ca6071c6a682531ad60a1c6dd83191b290a1e23a848f055d094e0e38d4d1c8e130c72982531c861d6c22b860f1c9a0fdc143828b1c4e348471e843326fe11d444c4457809a48448cd8475055f5b34718428b87ee389c1438d21086651bc03485e5014e03da143c70f0b52169421585191152229c46e8901123d094e2618e530eb6071c6a6882d1c9a0a1c1298e3c850f16a444c84c708ea225cb9b83e310ea348421794411c4d094e15c8d9504a63484991818503ae078437486b084a7094c95f96710bc24a14294864e84a700cc23a848f1c62198c18041c78986394c1438e470eb611ec70b81c71ad60a2c6ca8615257e094c2d585a70ae222e4474891b1b8a0abc70287770396331c66d849d1749071e1458d950eb612242d281c7117223a448d8dc5062e0abc702428b8ae638f42b888b911d20c5448d83031c0a37144a58dde850f130c72985731c7a0a1c6ca828b1c2e115c2378e3088b30c0c6ef44578c02115a145c5731c7a11f42d88e30850f130c72985731c7a0a1c72185ab0516135470b847d1942137471884170872389c22c8e4d2db6220226ac5731c7a02dc1e984ef2d8a0c146ef428b8986394c2b98e3d0c0216ac6b585d71c0a1d748f28e312d8a0bfc6ef42878c0216a42d282871c2e00ec24383dd0ad221b472688a909aa0a2c6ca44d5850e02dc26a8e310ae638f4237c30308dd0a2e14585190e260a046f9428b884e0a2c69042878ae638f42d585a90b4a11f471886630902116444292131152238c2d88d951942105c9318e050bae35ac28c851b0e26057c6f982871a41175e08593868b6316ac22c88890fe612042b98e3d00720c64a2d85b11ad515ce2b98e170be238c43018e470bae390c2638897114e122c2d485a51b760f8c6ca841706320c5428d8d6b1c0a056495d4603891222622ebc48b0bad17c62d58459110a1f4c26345d7a8ae5cdc6dd8e4d07c634846ca8417085e342c6878e268ae700ec2b945518aa232b22d8c1c118a515ce24392c287ef16a42d2841f0e1e264c1fb4571891215ea2b4c5a90b4a1c3c21285192a0a4c6a26ac4d51a9913be6a68e3109ab385c303845688f7169c2d28a61090a22da22bc47b08ae21fca4c44c385760afc70283151b2911beb628dde88d7148c3e282da88d30ae46ca44558076180ca67440f88f211520b3c08115561fdc0b3440da5ee0a8416443fb92ce41d2086c5130a0a) (q (ReplayFast.packedGroup 6 0x3bf2079c417205d02c61a0892d02925574009801101e60664058824510721684b7a84f91d5236342d340f3802600442d280e701e628c439640f3868224b4b7a8ea92d6502c61c4834103320914221891e802f0144025825f002e04b40588065055a3592058c01700c209ec11f83410096097c058930709821e3c3cb86ff23860f32058c63b27b60d1c058829500c902c605880f3045e32fa1a3c34706a22ee21a3cbb5068e2f12079c0dd016232fc06082a101e649a2150cbf3068e31ca058c3b5242a304200bc06104f608fc1a0804b04be005c5cb812d0af2236c0588c8100ca103432d829521ea23cc2a193db0f7a49a49268859072e0ef2058cb97047e018413d812d11b615e431d8341002e105cb9280b1054243d4983860d27ca5aca150c8f3189a150a058c41704f602c43c79491265902c6a5d89610e861e1c8e14061847e0d04022805104be0044149833504de260405882a114624d0c0308c808543260411f86228163260411f8623130210841a0804504be0a4c11f80510096005c00a8011024e02c42bf85a111a60b2420882a120ce185c58f457f8162049c4c084210682011412f8293047e01442bf92f708224b24294844a8823049c5b684108aff320472f96431bc626c4a0a8b6c816308fc4c08421024e166412f805100964bdc032863f0eee2584058457997a20d445e044218af208fc21096b3057e0144025857f024e439a210c579057e0cd412f823f00a2012cb5984210aff4aec48a442186820114028801114624d0c86284208af30aa415f8389066a08fc1a0804500a2012c12f80110ea20e841d2812d082228c49a190c50986287c64044c3861e3bb2208c0510096046420891dd150510462088a830fc6130c2bc89bb159e30622bcd33f16fd130e2b285751d6a2dfc38a962a8823312c1a88cb2866b489411fc341008a097c0088335047e0a4c13984c308221f1431a44c38022011412f829307ba09ca25dc7071a9d104600883350682011412f823f052609cc2bf84110bd237ec2818bf509760e2415484c30eea2044b15869889871c1c1cf874d16ce43fa25dc011008a097c149880504e51046008804504be0a4c13985e90bce1774025801307ba1a7c2cb85a103de2fd4833936287bb1bdc774423f8682097c11f82bf116508fe028804b04be25bc32e84110afe1c6438e86590ca60cd41a0804500a2097c00b801309760f74261823f113617940ab8efc87bb197438e804500a2097c00885650b42341c1c483a107ba33f49da943d268912ee09387ce847f196432985030682014400b84c3047e411c48c914c847f313c08c8017165a153411f86c122fe4bec5b688b6882315fc29887190e3a0cd4028804b002604b43e781e727da340c67d9178866b15fc1a0804b04be004c00886fb066a09ec32c865d0e3a1984aae969f1ed2084411085370b9a4aec09681e727da340c67d82c9097619cc33b43358df60d043928341008a097c149826f0afe140c028804b00221e343e087c5132615e409689a525ee111430b8411135224548bc92bb1d0a0794259833500c926a60968b312c56012c12f8017002a00441c4927b2356103458f49a592de228c18795688af31c1c02280510022049c29585330b42018444d8579218a43fa11fc231047e08ec52581271515264e028804b04be25bc62548b7ac560ef4430885f11ee32bc6b68993116e2eb24c9c80b247e4a9c55148b79752081c5af4699965a22da19ad47f066a40ca349c6930d324492458c65d0895228e6278bc9187a2adc63f8c7d0d66320c32fc1a9186915fe1a0825f22c61ca413d898113260d0402280510022197c09397530f9e2cc4aae857f1161197e096966b113640bca9f88a30cbe16b24c9c7290cb2194cbc58ca322c60114028801700221f044e493f705b61dbc3b8812d205e15941c4966b19f92606028804b04be25ba4bad66b025925be1a088b3061e0afc77648b1a05e3a2a3e7d7310f9e22c249fcae3069e2e1a3bac127074d1cd63e289e68c8f0be478e45f58df61964323433b8f2e2e3c688833a8b5b0c3c837447b88f6010401c8f5888f742d48144467a44e1cd44cf41ad82e605fc114402d805a06b48ed8e98835b00cc01c8e7081ef1dd4a3e8e95005e3c8a071c7c105be16ca04bc17108f500b614692f722be025c0718533025a10ec21a843f005a04bc91e8109021606b407b84931dd106b630b84b90002117c4f98c3912dd03de04b80e3087e10ec299802d22be04bc4ed81090216041c29691a72576157c48a854d08d1038e04b828d22c5025e8af802d01c6025c0449488812f025c3c9850b020e04c2071c001127e457c016821301c6039460a96670f0203dc04b92e12c9a06b419989810e52194c32c84670b5a30e42fa446788be119c27c859912e9260665184b8866703942598333082524fe8af8185005a24fa4bad04700723dc24b7c5f504f225d201bce6f1e4600dc7c648178c3e27e200dc013003624ac7194469916e11a2208c4110a4e1052366c6fb1b5514f6591853d2205136e36684da8db31b6440b427fa5d609fc94449678e660b5c1c9836c929710ac7ad44e783424eda0b0c161012a2d02055c0ab00920a0c04a828d23f102ae1468ca1139e012465080ab274e060c2738130927b034416444e78212469a055c04907d2034c02491ed0bc2) (ReplayFast.packedGroup 6 0x1940aa8ce706a2318a0aad225012e46e403280a9248602a46208155158e0d4455641558a0608f43ae875b0b7623244318c3501a31b7c6304073812e032414982a7056e03449128072801b481c8e987ef1aaa3c840638321001901ce04b80c905260a9c15b807301a3049494f8899260d01ce04b80c905260ae403982a7056e4b1c7a082ff1e6901ce0648097052611dc0e080731b760a9c15b8475258e03440aa908d05fe420a0aad0dd0c020bfc3ae8eab005e4182068d0af05fe438a039c2410192019404b825900da01cc22283e480db096404b8065048201b4039d6390e5901b603680d1024e09040a48637000201cc89d87a880db01b41f28259012e0194064812701520a4c23b82b90f8e0dfc0ba8409054e0004780821925e60552204c149028e05d415c81270482000469495e10d3619ec15382b7217203fc84591ba86ff0494093824103820664217837f0436095c3e8437fa2f621dc3a78731094e49ec8fd406d87ca025c204817506fe130406884cd253e4c1c20a86ff00da3d1a068c125024e000403980d125610dfe6fd80a913424f6c11e83e5081210bc0ba850307e2025c03280c9052611dc26682b90162203c45e888b1bd20dfc2538915194e1b7c654437f824a049c12081db03de095c1bf4409812e032409382410002308c0cc84091bf60a4c15c8dbb054e0adc85c848b2375102604b83e50192112a1f2c259012e02a429a83d71846102212cc097019202a420b825904560a4c65083e50a6a378a1f2c41704b2025c064822b0526557415382b706ff4b1c8d8422ba5f2052c1154259882e025c06480a904b20dfcb7085e107ca14d46118bf51d610f9620b837f2dc2177c2ee9671024e332404b80c904b20a4c12092eb07ca1ea40ec81af03624d8a1f2c14b024a00041369331213a4f1c2c593a886ff025c0648e5e84b3105c0648ca11cbd08ae0928127000201ccb5e80d1982a11e204bc185012a02a40328089000242742858097048203440928127182a096489d827907ca08ac94f839f0b95096606b80770e5a4894881825906fe3104288940d158d0dfe66f8ac32bd2503212ccd7718b901960928127015209040008065030a02540448097213a142c06880ad182a4da4ac3822b04b20dfc1eb922522050dfe48384ff251e17a4a4d4259812e1e3c3cb879f148a224c27d83d72206124c5088ccb097d08ae0448279012a0f9494f86ff0e6d01961158065019211dc249930680cb08ac8dc827500c908ae064812504b21544115837f052508ae05485351bf6179c0ed81d904561b4cb2345e79bf605d4120800113a624dc3d4909d0bba179c2f480ad22b2561c947455184b2032405482411066154492383d72206284431290c51de118966508de284b3032412c862505260196975817525ee0e940328d3d00d646ca312c12506ff0e941538873074a46c212cc0c91c3e112a110ccdd198253fc62e40c98192090404a828f044243f44198125024e09641428c230cba1bbc9da8625073e0a7c1bf46efa44a41ba28bc461094113360928127000230544f187a68443032432e93f725ee20b411081ef03d64b7c0d6c9152d65032628b81ad057203240c388b2819304940d680c9099a09040938700835b13340938125048206b43778701851e0962377c5170443061c37741ad835a145c12081270442584406893f500321bbe14288b2835b145c9fb84cd024e58440928241035a253c3c986ef050a1cb406582e9234d145e15f81eb03de4fdc26681272c22049405482410002129c48a828f050a0a4445186ef182a145c37ecefd2a611bbe4e98bbb19fe254a266c21b043213340d881d901520904147827b050a06648cb868e8da707646d991b08c5f109488144e794b625d21c8c39109cd0f7631783dc83870e740e1448189021eda32cc7970cb1100e37e8402806f299c01b46c18f7a22022d5c0410b550086010879489830d5c260437fa7d606c4369837e8d3f095458f4699849e3642348c4751d5119ee3bc8c968cef1a443804673861e429a330c34f0ddd19663c78d4a8c8f140c74f40ff81fe258a31ac6ff181d180e3018a2a8be3012c33d45e582fe1d920a8c87311320542013c027061e191a2e6c7b12c39169e98880f1040a036c06c800506de502414d82dd271916969268a0e8b33281c43087fb0fbe01dc27c82b721b515e65cb812d0af1165e1cb8b968aff0e640d483bc8af31e8c7dc4543832e50cc39444218be21c8a208c8131f911036146825b057a22ca1a3c311061e3e5a191cc47072e2e4a11fcbf9068630fa088ca9915510186012825f008a049c1a380610f7604441a0830b081a037427c823f064603d40b18b10881b29ec1a78aac876b037411fd2cb2d2618ec21088bc80c3097c0258045002e049c030834703ce0d041da840d082213e41a78389161608fc1cc8b5089f3037411d87bd186a313442c863b084349343d6829288230d3c52d8aee881b0ed400b812700c20d3c52d8a7c876b005c0308a5b18b90c8e35487f50ff6493447d82d30d7e098c191434798be0cd61a78b3e855b55241a7835116a508fe12185911ed5005e11f801700c3049c4a34017802e018413d8341025a0cd498382a1a53e1bfca9b40b198220a8200bc06104f608fc02280510096097c00b83a1025a48941a080112aba0a740588417287a)))) (q (q (ReplayFast.packedGroup 6 0xd041048c7905aa07f49d68cab0a525ddc1f883fd196208de6f48ca481c300946258237157a08ec658963110be23dc35487bd0d7e03845958abd041231e411b8cb10d52312c11d963110b24934481826310c21fec04a8a150c760a4c3ef82b71b76200c0f585970b3108de0708b2b189608dc190886110b2217c46287fb249a23dc6258349195e1efc55e80dd1962160c35496932f060b4c3ef942f0d7e2e5c05e85f912b90d261048c79146214bc122966726590c8655e823b25da32c211bc20918f203845958095189628541c481eb0b2d038662580e102b2082463c82370a06458c69342379896038465791d7069e312a070c2370752082463c8cb10f7a15e4281835517fe0d2409d83bf10ba218442c884b249a038432e87c5116a49d455e8cab27f64eb416a80250d52037493483210419038692688910276082463c8cb102b232cc2f7850f0dda0d346759255194a1a9c26a872f01c255ec6f48abc81c30b5407093591a320c8614a8321033a0e1c61343558af2140c11b8159041231e44448cb30bde0d546c392552aba216465285a5004915e60ac85af19660d542bc8bb12d6516be1048c790cba14b479e910306922ffa2d6c0950a15160e1048c79012a076c03282411ece4cb2104c209196232cc3228abd1896286c35480248413160cb358cb1157a312c3de8b2b010216b45cb85af0682503410486608b5f2cac2d68c4b069e15e22d6c58325fe32d455e808118960d3c25f8f508b072af465785831656312c20b8e3901021f740124583996232bc55e85831966191428892cb0049160e6258cb1195e2af411e8583196a16a465585051ffe58ac2d680cb279d16b61c48a13142e2db409f80248b531f041ae88fe8b070d7465787512642160c5cb85030a0a01941208f81195502460328d848117022c04885fe8b0732d46258d5124f60e6c0658b968ae70194587455d848a149448645519f223f247ea878b1d11146e766912f085644aa1e0c09907811076a2f883317ed106e20e841b1d71107620e8429218d142e03288ea89f7019412092991275136e09d851a899b01942d744c1846215ac69a44bf81ba009225dc86109f21fec9d1449fa49a455c16844798dea1b5a031c0632da50c1e4ab8e5f060e063c0c2958b2c4e0a0c23c43079cbe0a34ac58283060e55d2129c25314650c1e72f8417060e0c344fb81e32c4d094e72f82831266562c129962708f30c34aba42539cbe255c20b96d3030a094a23bd1d900ca542a152c5ed05ca0a9220cc0652dfd10262c185c683c74b449e281e30ff9094e00e908504a5100e1f08403252d0f96649910286ff18acb564365a86a598a19fc52909b10cf608493e100ca04c2195c24314b10bfe29290aa85e30a3c41242df8486148cb3342a1a0de16b4a92425986223c1a12bc065048207da115c83321fa16a20fcc903271e0b420f9c7c10b2a1c8c16f929a83d701945f641db80ca450a0d7c0a918b905ce4ca863e81a320a40684155a08a0c5489541278cba33d2092c065009607ac15c8113aa16164a068ce751d7e3c0a067d11720da492c76440c9a1ae0c0c82a401980320b2204bc2ff060a3eea039c0650482064c19f80cf1c6901be9de930680cb0004092812700ca05cc039874f182a076ca22806f03060d5c0c3835d019202a412081b505b2095c04b85950b16511416c951d05021f1c26d84fb09421124b7083d70bc24c5a04bc07303b6049c120812500ca05cc0379445015203241ae818703061d3c0008c15036a0b6412b856506820a04224967107e627b42b98eeb18f901ce03281b500e601bc03281730306061c1ae80c90482025c1788449266a0fcc3bb872c812f3dac8d781f905b246cc0d9863f035e0a942ef92bf02265aca039c06f00ca090497b93c101a6128ca3f82d880df0194120800103de07ac0ec85e500de026484e80ad00e64bdc2514073819201941a0835d030e060c0f781eb0002049409385e5182a0764120806f0132427405680732a520e94b59972703e61c3c30c8a6d18c226646624073893e375c6f1844b18f101be03283a506ba01bc0c18357030e0324224839f276a3ac4396406f85020192036c2a106790196064806519760324032806d01960614299806f199611dc11582bf057601cc61280c9030a01942998477045612ea039c097005101be03780650a5614cc0ec8241000204940938877182a0d940c280cb019201cc72f8a432dc232842f0930480e702a40008127048221dc032853303b207ac0f7852b02ea0614064806d056e0a4c49b909d015a44542ae939507d21064451406f80ca14cc0c280c900da032c03782b919422fec6b2827523f501be0c280c9234e0a4c0378072812f55ac18383ce80e70614064829325d60b22036c0011dd21a4c249406580ca01cc63180a900ca0554281806d00e626b467040738dbe01b697b809700da034403992eb019205648c88f751dee459c2fd891c80df09040378d3c82ab01b404b80c90482491c22483e481a301cc1318097015209040aa825901a2308c0cc9247220604d48de8409047a0dfc6688c59180638bc376832a86ff141c630837f1815102662e8c07199a08ec1bfd5132859034612c80d10152490a068c50304b205548eb80d084b3019463180650152338404b80650152090412c8503248e1c2a12cd1d702ab) (ReplayFast.packedGroup 6 0x4ec0d9813b19c6037c42c87b900562cfc1d48ac5011a2e841178a3d148233940d181b5025a30141cb84bf110a0e8461781a12b8e137406080b9017a04dc09c87c911c61a2c7eb413b8056023409d8ce5029e05be59f808d17420d640968c0518120e5c1188fbb074230ba09dc7510296337409d865d0a8d04ee0468ba111f221744008b3f158a323404081a306b2302409d816e834702340a7402b805616a40a5966b19b9052e672808d12b62e82015cac5011a2e841178ce30f72037c43088c5112200ac107824519ba052c66b895b046616f467285110aca15d43a08c8d0ac20864064414b83463372015cce301be21840468ba102963374015895b19c900ae67187b9118a3374562808d174208bc11985bd0a2215d4646802b0191068e462808d09822e820a5c14b0232338c06f8861101602345d08ac50a4a06cc6728639128625042b28cd7034603220d9c6df19c5052e67180df10c223143dc814b19ba27642ae419399ae5ad4064414b82962b140d98193012a1b5464641b3958a140c9fe40df811a43645d0408d811a2cfc0548cdd158a317c11d81b319ca1ecc06f85650b7a232443181bd004a30d47148389092506f65628c5f047606cc67287b3011a2cfc0548cdd01be15942de88c3238e01941208f67097e4e8a0d5c5372205023662f808d191a2b140d98ce50f664fc41a7885d10c2200446281ab2ab2333c66e82df26a6338a0d9c08d191a4bfc0708cdd19c6144462f89ad19c502360468b3f048201940548cdd0366339462f81cf2c560e241c58c2f26d20aac95a41b398be023459f80650366450c67141b3958a023459f80a919ba08f406f85650f6216f446488631c5d02360468cdd25fe1864046870319b902362da815918be0d3c4b591d719c6140c046956681bf317c56280a919ba08f403282410f7e037c06481b319ae159c2de88c910c606f46728ac50f7e0e6461a41bd958a0e8c617838b186906ce06f80c9015233740328241036607dc16381bd19c90b1e1c4805e81bf02a466e87bf00ca09045628257058e0cd466b8cc30366567406f81f7016e288a19ac25719ca02a466e87bf00ca090456282c719ae1dfcace8c2f016e0e3c98a8024858f3394562823d280622f4464884f10c64f045fd8c2f275650b2015cc5f04ae2e8467187b9158a009406e869d0736245c8eb8327245a15942b585030a0e02dc4308cd7199e224401582190949095e2ca8366837b032412b820f036606f45d08c2f08060b1c66e42578192095c8e88cdc84af0e445d0825707120cd4b158c5e87232b1411e80c10aea317c1c885bd1186471c9a7802488072b140d08be312261efc62f421988ba330c226935d004900ae954814b00020f841ef920d22fe2e849d4802b0aee100c2028ce508c608621ddc6d119b90e6e1a88ce287231efc3dc8cdd18ae338a1b3c0650473034c41342198b124aa453282190e8213fc3c7879f0cee1dba0f3c23d19320d9c51f414f825a30147dc408d8b5a2cfc11c91630682317c32e84f119ca50b44308891118a2b141cc8e6d12f21734a0195710192335c2b28b992b12053c9d48cc3089a023406f866b0955073e28185b5066a2cfc0f38ee32ace073c32e84f0866b140c0008065066a0a3404480950fb6152c0708c7a866b019428188eb2e02338c2838cce846306841a78231072e04ec16b89b907761dec3be885307210b3e19a834114820524b4f802504c609e413d80dd09a633743df92e719ca138c5d0930107364d3442c885b12b2493447787830d56127416744e380ca4a2224ec5770e42248c36e86988927317c000834115fe02a40f584fb19ba01dc28187dc839f33744aa8c8c8347068c0e744479a5607f21dfc7631106138c466438780ca47621bec64f00ca314a128c28d06f9092e125825120010d565108f24869b411474c8f9120921fac7f3434983720e12190c62113f108de0348d40841b0e746b041238c1e10c4b3c40e181c206d4000812304120e946e942098e7e1cf48e2412391a60386091828101c1048ea008123051e1ab40f78114824750042498ee90f8212741ac93b5074a164a08ac7c127fe5e22070c7c1074a4fdcbc440c981c20d0462583a9157a08ec65880250f7a281c06e86a927ae21744308859052a212c064835d06b22cac5ff813b041a067408a86f3275a56f426a82d50246309a08ac0e101920a3c146820918f232ac293866b0192082463c85270df203841ae8b2b0e0e2af401280dd19620d046258a0710b24934169885f11ee218444887fb118a0a04147828d1bd232941fe92552b4e111c657864f2d2636dc3ef843d02be3e3a064cabd004a037465880e10682312c5038859249a0b4c4308891041231e45098a17196603245ff8357165604546438caf014232ac3269255046d028606180a0822b03840648bff06ae2cac6598abd004a037465883411896281c42c924d05a62184448820918f2140c2f7850f2cb6193411b40c999662af401280dd196203841a08c4b140e216492682d310be23dc9eb86a91426285c18e811504ce0d7c33380c90dc21b7c36d870f24321ae2064c0e106822af46258cb1140e2174425886111220c8401293d70d52045433380dd10b24934169826712120a041048c7925ee284c50b86df1382321c32086db195e486429780c8864303841ab8bff157a)) (q (ReplayFast.packedGroup 6 0xb41819064805b00b423a80bf0606433a05fc3550eb61b1401c966311da206440f913f06061f2c44a88d521a2132c6d284a9096619141fc90c2805b1b14028847d2ce248443c888e5082e177c0b984b508e202fc23387972dd21c1c01690ff12fa3dcc0e68ef4840f0704103848106a9081e18190c8840b263c094c37d036a03d402881091202462483c90452306462c2fd824d0c42075495d81292ea2461c0e08f6f226e1d6c22d803922e6418484f837128fd080e1b28da483ab01441c341cf8346014419e8123856e0a8207ac28f024603d20e6c6011b4a3b444828ff31046528a091c06506fa20b4028812728664764091929f244a41ac88191011d8642a42be90f281eb0a3c0e692bb00a220b41c4828501ea249c093863b0246073c12482a0839f33bcadc8c4d0a2903d698980f50b8e47ccb6c8e931df10736147882d22060a140a741c39dee1d7476641b3854a3b0417741a78eb641820d1c1a321320aa40e141a3834e45440d182bf2221068e0d39151036a068a0d3c1a7205206cc18a9110836706cc0d390290c0a0af47ac847b24c1070e88881a7062a40a20dec621085648ba0d9c361034e40a40d98fbf037a42f40e193b5063a0cb483a828d1dae529440c91d31e420a3c8a741c3834e40a418790e8837b069c18190288367069c18c9028834f0adc888828103470c2c874419d8b8e17243c795b48327544458e416fa2f633cc469860d0922587a0b2c2f92199053e18790448297060c141804500ca4764150413b934603045b18b7882430c5c18a8e7a823b047456c834315ad04761a7834516c1046e2c68353127d043e1ed8f1e819b033428b40f58b8e17243c795ee81db516ca258fa081bf03747148327093e2162062d23f108502fe10d82130d96157a01ec03d1f1902ee0968181000d02365888b07071a2b72011cdcd236a215200fc2450a4a008a002cd6524764482001c00301c20012001cc5d1586000c6168ce11396216c4778859109e21843fd8d7d000a08ec015801f0482019404680bb180e259c9dc819d19aa07d42b2858b283e032205dd2af02920d6c16a84e3281201dc10280f4811b00140328241000630b45618c5d016e0234603969f02920d6cbb5937d01a6138c0ed81c704fe322c4c28252811b01944e58859109e21843fd823b12ce509c1028ccd01da14ac03b9700803f2cf462e8ac3000630b46708d7d146e28e4383808d0056007c064408d967a023462e80031afa338400281c1185a2b0c0158475146e28e425f89cb10b2213c43087fb0e6608eca1280f5155600bc03c80bb05ba0fd43ce809b06dd02eea04958f034a1e72046cc5d1586000c6168ce11396216442788610ff635f400281c1047628dc51c87070056007c06480d3011a048408d83052812563c102942501ea01e43ce408d869e272c42c884f10ba2114400823b1f7228dc51c86e3011a502418d8203034a069c12d816522be097403c8e5c811b0b5c1ac8c06803f272c42f88f710b623bc42c884f10c21fec42e88a10e661ef411d8e230d0e081ca0f86bb1cee1b8c36e87850d461a9494585a70bb6232c40a87e1114a235c05f847f01761f4c43a883705360dbc1b5820504060c1408180f51556031425684ea800b000c6168c5d00562e7cb458859109e001467083a7003e023459e4005805631740018c2d173e5a2c42e884b10b2213c06f8c07000a0b549578b3d025a0d3c08f83591f7100165cf8ac30056000c6168d89000a0304064869d0f823174b458859109e48ac0a18cd481bf0684118834312ce2cf4ade80df19c1001662e968b10b2213c430880b10ba212c0d08ac30476073408f8b3d003e33840028c07068656f406fc5a919990016b458859109e218440581a10476073408f8b3d023a1fec51b8a39255e0b541b683690e72001200fc1a12816259c16a801e800b1ef4a12931501e2036406d829b000a4e3200fd2af180d000e0158ac318ba1ef40018159069e4fbc42c924d004a49a414a85f310c2202c00f8b9f025a047c7dc8fbb074233840e18cd50e9a0d6416a8b9f005631743de8159069e4fbc430880b19c2070c66a812d023e3eec42e884b180e07f49d696f501bd007e00f92f700562b0c62e87bd000605641a793ef10b249340129269052a217c47b800103624da41cf8ce1070a081c32880c901a60b644ed40df805631743de8ac302b24fbc43088910e0e088466089d5143237a42fc82988007007c0158025167a032c5cf841706c23174561823b0e0e1aa41cb930f25da313443088590bf21fec92680030fbe08544814003847631342fc80dd0d521ef41a193d7281a39fc332826704ca000c325401f80563174561802501ba322c3de80df167a0d3c00f40df8d52322c11d80cb06ba2e7c1cb92ef189a218442c87fb249a1f7c48180770852098c27c969f056e3284603834321b50236096820c8057317c015839b158a0d0c1678c08805700ac667810f19c6037c43088c5011a337428383ba811b043c67180df10c2202c09d808d17422b1430c839723a215942c2858f0325043e09d835d021e02345d083970056333c646814b19ba1414a6e414bacd604ee0158ccf011a2e845628b3f0276338c0d1816f079a3014672814b27e207543d98cdd10c2032422887c51016140c0e1840919ad04ee59f802b199e02340618ba08057) (q (ReplayFast.packedGroup 6 0xf4c14182751ce255fc798803500b653043f488e11c6d057e0af828105860a6a0afc29b02be0b0e1a98f4482bf3c940af83151e99057e792815f1ede02ac1e9828d051e55fc15292aa85370a6c146829b1e8a0c3c1418f2485370a6c79282c3061e3d12161c29b051e02ac738803507a655fc7b98f2504ee25f479842a5836a3c9405583d301fa2454a42429b850205647388f4502ba3c447a2804f05f2542c79c415f81560a344568e70815702ac788815f06323c920afc0311ede0a047a28713050602ac0cb8f111ce2057c1428729168102ae0168f4d01560c2c7a240ab805a3d3414083151e4900c614d8f2505023d6414d8f2500620294059802d003e02aa018cf111eb200c414d8f25050639c48588ca1085e3d8c1408f730bf63d144f7944c8537096c7ac8a2125560a66028833c806304648af8031050639c2118c23b01ba08c213fd2f9082618cc983426f9256237a08dc0c10235099e772916f0852178a132cb7d1dc2107c77a4255882e38ec05984111d11094e2f4826f17e908de21a85b309e608da124c53907c908ce17b83b91f720c4c17e8ff8846312ec61a417f83b605fc0c0823119ea1ca2118c1db030205fc8b141db86ba076a117c42b2819076e1179143045e076c028879b045e14cc04a90fc845f328415081d506ba08bc2998222845f0d742a1422186ba08bc32e8220845f08842998728844732844eb422199420f4c05989d682730f4c0594137826e04e43ea421986323f5a107d05f208908361e98307290a412480990350e22205a103c1a322f636a2102d0a3090e3cca101c03b0ffd079e33a8fba83bf133c48b8e24839f0e849a341cd88aa22ec73441c3ac4a1aea0b9d0591e52121c816416596a258ac58e414fa2fa33c4676412b9656047c5cb41298bba0f9a093d0591e5a121481841238df6504a089c46522a9040e2c0864720a503fe04081e68157014405580652a1646c2055c03300a247647b68b69054e03fa052c1a3005a02cc00f803300a2029470f91d92361029614080511c3e04c40848cf880674bdc05280ab1d9a105c028828f0502407c019810310a24612081d12f02063c6a052c0a5054e044a052d0dd082e029484a913101563b3489781130bf2185415c81231e9a0704017906108ea4afa091c24f01563b3415c8f4d005e02740558ecd00a20df48948275079241c4096813102b203e40ef4113a03e0c3c86e41038c4209dc83840a5861e0a1480f401f803e00b497b80a502061fda052c1032261007e059802d034654ac0918127003e462c0528615266e3dd42fd82831dee00bc140910912ba09d483f40a5aa5644c418a904a803f068c01680b302461d44093863b025601dc224801f025202943ae85f91e9a00bc14090dd12ba09d483840a582521d44093863b025601dc224801f0aca105c05281590eba38048c28f4d203e00bcb3194f70ea61d5c78d8821103603ac30d861d1156236426a85d1117a499428f40a580a2044a00fc497266e07b42ee85a103da1d1491092e928d60294268801f097a1052095d52b0255049ea958127029e0594218875d223505963ae912e829f46442189166824f54ac093812b8156070a093c3f100ee11240288285024d04a63ae912a824f11dc2c94123834600b4028833d10a203d614091b0816700b40d180510166328442840b3816603d40288cf5194247b42fb85e1024602ac766918520e244bc28d8215063a2fd42c9412380a23284091835d0225048e650805107d205540da81230252049c3bb41298252542c5a493c32cee2dd4095972d14bd04a60328d80824f01448f685e1024e0fa2091ccf51942048c0aa4127a7ca04042c48b492ada0f5a091c70f062a4122081c75f0d6103d613b80b3994222ca016c02d04ee073a01cc02d04f2068c01680392206053c161822302c900e613b8279007202cc07a850319264dc409640f58a06014407a96e128e60ff4081912309c1040eb70850304aa51cc31b92bf2cee48343828dfa81eb1854028812f02120a82059c05100ca476409140398a06049c394402d834600b415b80391fce02cc07a803920fa1c3c15b8fe7036a41fc1be90770d8a0af47989663103e0c0c46a90651b4a040c83d40b3861e41aa01cc039056e0afc2fd8621049a0df438781292086412c1e486c5016624bc9a588dd0cc6235481f8da5206e411c341848b019102ce15b8129057e412c01c870f0c42093420f842b206a3a64034837d20861b1402882bd051a3c9415081030f02411c22d8ed1207e02cc7f9412980721c3c15f843d06fa0adc09482bd051a39c47778ef72cc61b14181881f1d6623540818da51de504a61be82a102060c3c15e9101220a3d1488486c5040502fe034878080730adc07a9049007206d405f410380a220ea01cc0f523220adc824860902320aa415e90a11ee6199401c96631032208440e92070fe2239ca2493b312360b346a1920f24360c04a2591e3045e20244e840bf861e441a016c1a3039e0a041be81b501ea0144094824b040a03f40c39399025e4c4c0e081250eaa00b4800900520923f9c792904320963aec823862109120f243ad845b207e040c2a080bf0dce3fca05fc0bf2a39040e7158102817f12cc1cf87a4805b061c9cc81251d5a06d4016830321a500b61be802d0606432a016c051025e03e4495837d040e) (ReplayFast.packedGroup 6 0xa3405e80c11d323a9c56d8ef681b7050c06d9749000503be0a180db01c203bcba48b9e8287050c0b6413d827a059a0b6c5030102105c0709161022a0e240b580d9069e4b3c7634143822a03bc078c58f02024b7a077c115056e0af415f8081082e0384077901d07d103be0ac812d01921f6418c8eec81c71f042c780e30edd036e10485b5082e04541c485132c56036407087c1170a144c0ac96930f7605b419390930239036662e816b01c2037c28192f7022a0e240e881d300560684b4987bb080622f445f88c301de376c06d80d9109e49248e3814301e2316c05e856b0e76153c986931d078e51ec127938a8413047c07f87bb0055074e97b81d283a30204015850325ee04541c487c12d2622f442781d10ede1ab43a1874106b20d7458a8af527722c120e8d2f703a2074e0e78c1883a315942819693117e49240b580e101be04541c481a103a607441ae820883a715942819693117e492445e884f0f7605ac97b811507120eac0d081d3283603a444381350286316c91593b905aa5c8c5f741438f82050c064416b81c22dfc0b58503111e04520b5c0e101be04541c48b9117062a2c0b580e1022a0e241ad884910b24bb45d4435b81c20d6c1a0834316ca465c13d92e686b703842958ba7022a0e845b895bd16ca1bec1ad919704f63ba20b5c50315be02041a783b710ba2004267816a8413133cb158e24822b04541408359036a18c44a682090752045414081b506ba24ac4ef87430e7e4d8a104c115036a0d649f293ff1b9218c41408264822b1f0408a82090eda1dca01fc7bd007d106e1808e2d20450f9e08083e688332c6458b8a7715ce25a44b68b050f7604fa182c2d7119d04fe09f85bc829305248a34177825a0c120a4c38b072e2dba037c14900dd022e0bb808a881729ac55742d9836a0b62196c32d0a9907d63c681f487d701942054001874a00021e0c67d26a1035609280d487534bdc23742b580ca0ad21cdc0650be10e1e97b92388127105c0494379a5ee48ca1bbc89707e5059e11a8166867704244af42658f6a469a12bc38908ad064620b819083f71af434a4177830605da0fac799067507c61e0854883bb013c33441898ca60ea20a2cab91916321c61f40cb82520d0403284192e0202440a485950b1605140c480cb12e106260a28129012216543964145851e0d74048859501521f1c12080910b160194984970109ae165420c8e35028e05240a2837908960f7c24583e1070e34c41cd84f71ab657842d983770ff104a614782810312105c120806503ba07c4146926f2e0209940948bf683e30a346f141dd84820194069976503ba07c40328e4483e3090403280d32eca07740c4806512ee10ac1468e8083bb0a340c4824100ca4c241ab848c83130624147818f00ca095c14081dd074a15a20f4d735034610a491b41dd8f2207a20c4c18f03ba0a3c0f880d300ca09040c481f503f60d5c2748281113907c620b879107d607a61c0831904a907761478281031e01940ee418986ba0a3c0c441dd97ce0c64ab4418981521f1c0c7817b048201940ac83570312077414081e92eca227444f8d25096e154418c838083bb01940c48fdf06ae090495a848d1f5d06260c7841703e2387414781890836590a0c4c06506820d745178357083e07740c4885500e5107e06b8fdf13ba02dc2b2891727aa2ac45548ab3152e191428885b888370e241a080a9048201940d78d7d01964ad436080b7083620341208065056a1cc220dc39915a5104603281968813252c6b743638ae25e0206fc88d06c6037c45c4195815227140ca440580d24f1211bc237060d100e527969287fb0c3c1888f8c868b15141a78345152d0fe6b158aac87eb249cb558fff261605b458843e5899e3894b15830923ad0f6e14682830232275a1e6c28313ad0f2615e80348777164c35b8b76811b57dc56a40058b1e0af497f946d266a16149ab873f24764d5c39f828925fe0324002924116d602340408e1087733d940f340df84762a2a01fc6a901bd00f601f85ab00790c1671291471f7500060008304836700040d9431f80020c7a104c001041107ce00081f2875b000485940e38002038a1d4c0010be90e8e00085548737000449a43918002495a0f5c00103d50e3e0008e54844b000411241b9800206e205ac001016906ee00081ba871b00044cf4387800227c21c2c0011ead0dbe0008a6286db000487a436b800239221b4c0011c7d054e000815286cf000495643658002156a1aac00122750d2600090f68127024c2a98190867b4b645b341ab821a06aa19ac299234d0cce2c888e8865b3b2c2b6432786b20d745b0933b15b10b3e4888867090e00ec2fe83c3049e4734346863d059d013e0278476862f1a1c064415f87a6057a182c1eb17610bf620d90c12176108c75742f981822e3217bc2d52c050bbe9338c8a83cf04b40f342df875a136a16eca550a7d0b5e34b8b11068a2fba167c67f0db10b3633e875b0eee2e92163c6152dc10b0e24380c8854b000402182ab069108e62ca8238821b2e240868db084cb0994778415f803e00ca055c62104f23f9a01ac2c31e8a0a3416382c31e8a00d479280ab07a639c4abf92ab062a3d34152815f1edd0b1e161828f1e890b0e01a830f1e490a6e19994e682bf02ac21380350d123c9201ac2811e8a0a147b9815f0156))))) (q (q (q (ReplayFast.packedGroup 6 0x59ac09692f7197a148c296806701b60f8c3c881ff032219d47e740f1857a0452033c7c325fe0a44033824505fe4ddc85592d326fe0b9c0bc8307021603c463c410b907e583a078c7c300ce4b4c9bf90ab0506063c97b8eed061e45ea033c06700764bfc096829101e210cc12880d281e3019c01d92ff025a19c414880d280cf0a4497b92ff28da03c49bf828d0e5200d4033811b0c4503c697f87c325ee03c42c297370c2251b4141828d00ce042c101830f1f21042eb9b949d0c2251b414891790fb211b423891eb0cea1abc11b40f1851a1f0c96892ff0c220a0c97b87772536372c423897281a70a0c01d80bf043a1ca402180d302c23e42069c2830076411405fc30f008502ae03b80f307a603c2031c3d3021e175c2418745202d010e141901300ee03cc20b8688807700ec20b806308ea02aca428042815710ec0d1403b8876068c01a803b00c611d421d81a3051a10d421f8f890419010e15c804280d30c647e24067a2f60322031c28d25ee02540318435087610fc20b8283034600d401d820704f2019c383820d2e6a3bb44be83fa80cf130c311406385721034021404d80ca2922024c781234d010e02183db1f21010e02483d3009a411402180bf00c64f1497b904b00ce10dc824870f00d239ac3a285b080d302ac2ce406787a60a44220406380920f4c0268043017e034c82190450c0e0074033806900c63f9c81a946b0de211d427240bf882e101468d404381a6410c026904500920f4c0218159030605f40b88945107e11d405f8291041d02fe80987130c0e0f5443688a90a3a0a8405f903481a7042c069817d02e220fc18f40d382163a94031c1e103ae1ba41c8404d8086061402694392085013616086c500920134b6a904b0b62018c148904880c740d402483d30786396c30f931b10ce0b148f8404dadaa40d40c286070786010c031960909364ba43a281ed0522105c821904b08ea40fc65c90490d8a4c6c331824b1ef5012601688b303060eea019c2b903920df402681c7091e0f4c05983df085e00b400f8033014a20b4024849701a606ec4808cf8837704b4490852f16ce0a4c0dd827106c907260e38497040a48247c89047057a125c80f81c901a60b32102d4590432071c24b848f08ea38243ad82050cc60c04203828d0799081618c8fca8407163c09541f985160af4b8341f1ac92068c0f8948524b63a620f8c1a3290a16dc74c41d3819200ac663822713322b220e8c7d9062245ea0e5cc3f047e0d3cb4f8b2081d7115443588e710e21fcc4339207090e180468e82032892512cb8880eb273d06b65408b5516ae2d441e88af2833f0aa47c2405d80ba065a0ccd0391d3906567478ecc82db3d548d1416b8f7e08bc8eb411b823629fa0a3c34f2205050e1888fba8277037c2088926826f02b489a40f39d860a0ca0e802d1165027e18c8fb8809310ec024806308fa061430880d32729014e07990dd20d6188412685f90eba18540298dbb07de11d487c83c7013e198c7dc9219009e1b1c85440f3a1ba19f4899867d0f1200bc2fc910503964184153909081ab03bc02e81370276050c06a9671030e06d414780f2828704ec02e818701de0914b3596bb2ce2254c6f1862d2e4a37340f8413b80ba061c855813b0f8a1cb209dc05d030e134209bc1372d6601740c390aa826f0d7402e4131802e11da089c2f505f903ce204811280bb03bc9a18245015259ac02e819904564bdc85581472ce203cc5088f6518f203c68bd82bd21b90176b359671073601749bb87c325ee06b202ec5c1055e0e6cb38966b01de4d0c059803501e201742c2855725ee350439682c32aa901761cd8035016600ec1e182af2ce205d4b3580ef2686091405481590cde18fc09b8c7922f648dc10284870276093c04e827f002e459c098805d01f21f3209bc24502ea19bc1cd803501660abcb3880ef268603240f49237090e50f4aa940f187360324b3892f722f103be1418245030a060c0b881950541038e20e862d0c661caa03ec6530dee1caa03cc6a901ba0ebc11e8fff08063ec49658363117a232403c807d249a49a44818665013a03bc70780e308a503be28c84dd1e4204dc41540e381ba06840cf81f881231fb41c1408b80ca1334434808b0121036e30783e681b303bc07880d901c606d41a080db051e372494d8565167a245c58840f181de036406d80e1022a5d240a140ef86ba038a06cc0e306ba038c0da80db01c2045406c8cbd01e204b41c48b2b057a03bc7128ad901823c42077cb2b045a0d0456e80c50ade2cea06cc41701b603640718341022a0e2428194dd1679038e20b80e301de14c406c8503022a0e240b3d62b000503be06d80e1022a03bc0a1cb2b15ba03041e440ef822a03c407180db082e04541c4816b01b21a0416e863b01de159452986a102864b6c5a64143882e036499e811481df4bdc35640e381de050c3e087270df64bdcbc5876f19460b6c20b80e301c208b42b280db022a0e245958add16220b5c062414380ee1f0416d80e10442050a077c7c101de088439482db01c20a440a1c1971eda03ca077c7c10e4e1becbc58ca305b6036c20b80e101de038e07182d7035503be5958add16220b5c922802a81b7038408a814301de036c15e81670e520a440ac812d14a2030406441678ea2045404080ef25ee0af401a82b70552) (ReplayFast.packedGroup 6 0x43c47a186df20c1078e84789191fd9073e0e190f11da23d0a0e1cec301ee246480d94ed01d63c7a013ccf3004e070c48c8401013a3fb20b4c02900c211dc097810505ae5c8c4a34133876a365a098c03b03c5031606288b2820f4fd4439889922e1004e0088013036609ca062c0c504ee00a40838005022a0e1c099835e820f06d40628125059200a4098805105320df49f0892b2912041408391af223a270c3f38243065a5df425183df0cf20e3c239410780524f84083829900a2079472b826f0f4a5c8425c4131836a0314092828f051a0d040b4813105920a5401281cf088a30fa0e7c02b27ae0e64564413182d24a92062c029025901ae133956b13ea05a42278a7105521d6c19b8930805304c4062806b00ca00a47b68a470a5e4bdc0ba81871f12012c150806d1316274c0738379074222ca098c06b005206142228029082e01ac142839b030e0a840988204837f0e842c481be818b0614014806b04f61112035c187053201ac13a91a701230f4c016406b8532061c0148439030a0a4c15b91b0805306140c38029058e5b84416829902fe08dc2ee91a70526086c0ba818700ca01ac8f781f50fda001429a4029818a09ec01480c5030e01947b68275047e14c497b86170122073c1ee92e704e5073e0258459039d012e15e804b08ee469a0e7d2f7148e0e9c12682c90d1e042412981b28123061c0628275047e14c497b80290c2e276c29580651eda291c0e78459049a042423b919f131602444e9424da34e2e2c2344091802a086cadf809109b21a7c1bc87490d22226a11fc0c504ea00a401581870a0608fc1268005074214d4a548a1102890936014872c847f00a411f824b800a1cb211fc065030e469c084919f148e00a406292f70c2e0b2439693e52c8e094c0d981fc8053061c0c280c504f600a40278f7c818b06140c3824b047e00a4142934480530f3c17e80c5056e0bcc014423f830a061c11f824b030e061414286fc8497092c126818702ea01b412b94bb17ea4c1c3c7879706fe09c41d0877084e3092c3968257849a0a140c3817500da042403285312d3e0e8c97b919f17ea073c4c595af1eca11644e984b506f245e467e424d809e4f62036c06d2769092e0c2818704960a4c0c3929f030a0a9c15b824d1d863b34508811504ad0936032818704960adc15382bb02b20934298811508b2095c85b8d1721aa282464e85a0849b01940c3824b056e0a9c15d82b9253e0564508824d25422dac8978d1721c6341486d82518bf216da126c18704964a7c50882b7054e0aec15c815904ae43545048d171a0a16da125c285030e0a82062c0c5079d08fe0278292846f01940c08d3a803714c4291801b0a5a1f14157822fa87a2fac392401b846e14b411f871b036a1f1411785c3025a139c9bd96710036032211fc125025908de07e822f865604b2110c285015200141088878839307247c54211882e08446508b7684330a144e742139d9a10ac897421187a6105c059420d862a48d2104c591094d081e01689d6840b4bdc10342039ae230fa0c9cc430a26064a0f0cb8501f62d620adcc75178e03ee06e840280b303a426e815b01f601620ebcd9d2d25074654789ab134e229c5d741c98c8a00aa033cec300ce440a0ddcca10375071e89784291942436a0e1d1410ce63ff20ddc2832c8506463058a74831f3284b2141799d023914215897682ef020458d9683166d05865a08081158d027e1a3809f203504de121836680d701ac139411b896604da089cfa728f63f32085c34103d60a4c53f834505720402045c2bd011504061008f690526013c71a40f18d5208ec3de83bd124a313442c85f9042a0b8206dd3e5292103660218ec2803745e400d8cfa81ab30a463540c5822655aa061c173091254f2049c0931d462464746409381261a2484d924b20b9024e7ee8ff712163fba033c42721dd008e38b8ae0800b0014080858f25be39f4002c0c9004600146dd92ff215604b44c3802300ce00146dd87c30b9e084497f90ab025a5b642b296ed25ee024c9f2935b02ee505c27e8af1072e030a049c02300ce42ac4a380051b764bfc09696d90aca5bb41c480c3012636ec09691a306be5072061c947045a030c81380c515e1019e002802321564bfc3e196ed0b9e084c033812d2db204543b380d512f236ec97b82891a92227206ac65d28a9019e01580f1022a0e2411687290e4e18eca2a860f0862131437a86fb06d6004c18282d708da447c0e14005a5fe4bdc03380232db242ac06480d5000a4bfc3e192f700ce008c85580c901aa112c221862d057a196c77340d581aa251c0bc917b0ce2042a06ac8b101b1024eafe889c8047036c064850300ce4bdc3e192ff0056046c0b08417006a05e417f937701aa16140c780c11746191404994552e4a45e401181d081275cd43c88092831f0bfc01592ff158e2a2455f86450dd6243c55641798056105c0968179158e26f432287d928aa3f520bcc02b006a105c0608add17460204322923728aa3bd20b0c11b0056036c06487c325fe00d40b092d30a42030c060899717362b745d1899b16fe028401240c3958e2a245568a7b01862afa0b0c2f91571046e97f82bd295a0ae497b87c305124db4420826481b7032497b92ff2cd6045429680db057a0366096810b01b226f43ec410b825a19d43ec40dba5fe)) (q (ReplayFast.packedGroup 6 0x1140448048806f00dc0a58072811b001c3944073881a0a3403992f70fb20c3418980aa806f01dc1468037010b0f4c18780f2806f46fc01b4073861e01dc48c80f2806f4b44146829104b6021401b82ab057a51b4afd8151046500de97b825b2c9200dc12e882110de096c01b92f7061e45ec0394085851a096c04282bd139d021697b829104b6592401b808481172bfc1a280fb1021021612e882110de11d4146807380ee096c187809f118e03ca026c25b13ad0066053893c801b14ac14d89c6800300943548095075e02a403282410ae63d9c00093db155a1ef40068ad1159a2a7491686f310ba216442584d52b7a4eb439782f71549003604a824100ca3d9c54d8095048201947b393db0ae602a45618065001a1d2c1d280730a0602ea006d22d10ba212c36f93ad012e0e940464001812a15cc20b8025001a06bc0008019010a140c0268341017102160d7823d01ba1aa420b83af07d6022c09a8565257a028c6f7977b117a00bc92684dd120649a402d8665010a1f847078a010dbe27ea026c23d01ba1aa4b4983632596075c2018fb1118222f42fc802f10964934481862100b602143f087e9240e474c47094491e42192c36f95bd18d1006606e807303d6140c1b181d7016e0a5416c400181ba387c00083a5050201cc281836303ae02dc14a8018801b009497b80b906820a0400683a5007d003601280b906824f5c14a824100ca02a400681b1073e5d940fb94e1042d003601286a90f7a02e41a08e2910b249344818861118a4f5c140823b01ba4bdc01f80b901521f1c14782810682025412080651ece15cc0e092f7082e0af400682eb113e13a4692848d05d212d40269309036e159428185bb1a0100368ce83251d0239141e0805b0fae0214b4487e10fca027400640b9812a09040328f6709c607ac4a882b5056e12344b940598aee01641ca80e880b31eec06e83af0aee4f3407480a327aa22f40d080bd0172016451340e98d520374bbd80a31bde4af433f802f117a493416982d100b63d7441a808481a3047c1a980c5a206001c7dc40bba5ee0d2c49c82b2814b34dc04dc007139d01b61fe830f090e096200fc01f056e0a3c025c3d300d9007e04d865d051e026c21c9433050a273c8d38109003e43f49f0401f851e0a148d382d5139e026c21c92f700964fd414a860f04f610c4a1983d30c7602ec151829f044a1e9431487790f560314208836d014a00149598135003e057c5f48b7316ea07ec5ea86bf11ea23c4425924d24ba0b441a58bc6814b50cc04d8431009609ec97b93f5051e0a144e791a701760a8c112829f0f4a18a43bc83d3014a1f1a062c92b139d02ee0848051075a04ba025c2b9051e012c4e740afa08a055418c802d1fa1026e1478cf5044501c63438c9080db081c459406b8cba0a3c651978b050a0a4431d82f10312048c3d087ab00d6249c03680710a26440c188963b069e03fc3548a9280e301c41a7827d08160c3c74d4071a2063b0c2868081159501b60368ce918da14340a3406d8a26440c188834f01fe2ac2035c06b169a2d1c58c806d16a901ae53d806b16a22c5c5778399046101ae53d806b15e62b9c576806d87321414b15406b924e506496588fd04fa0efc431839925d9009e32e828f194618ec0158af705e206240918c91124e006c1cc92ed069e29ec59281a915d1006e0158aa9177e311413e92ca802757a436089bf18dd001e03680c5000e0abc01396d50176004c15b92bb0a4a4312009c007004e006c97b80c50b8201ac057807125fa04b404d80e9002502be03692f7018a01ac23a8a69015d02ee0368007004e006c97b80c500d614bc95d812d0b2207b403880af9aca0c2c8bd4071800a5aca036c007000a009c00d92f7018a01ac9cc80fd024a16442c382d90c7e0ffa003c0c5004e01b409681e5015e1d3c00384f500e214e41ac80ba815f0314036812d03da24ac0358027226a4bdc25984a1015d02ee062806d257646c402788b280db02ec03692f700d6009c06880e982361282068c1870572012a05dc06d00ca3db4523802701a214a405d84b328ee1052068c06d00ca291c01380bb096651dc25740bb80da009c10d818700ca03145f8856320e60a82036c18100ca4bdc062806b13a626740368141015f45e4064406d818a0604032899d13a61e6c97b806b094215642cd81bf00270604032899d13a61e6c30980bb02ea061c164826506f602bc03695370bd6178400940c581a23db406292f700d60af448a92df019103160688a47273204b497b806b01d20e6c06240e9894e0bec15c804881a301ac97b9705024a031648a80c881370ae49cc804a80d7009c2178138805300d488380532211009e0138029056e03d2014c04f004f00a409680c5012200a4062802704ee0a3c1cf81c102620afc95d82a9057a140c08c806b0136456c9da835924e2523204dc0f70136399c7508eb701a22f9474a8d1d1d19026e04d8eb501d2492c1818e7881d305cc0618f3f2061026e0cd834103863f940d383d9295616dc43887f301363c6414b8f2a813708d41588a3b01d2026c7fb8fdd05be242a0d3cfef205a40c40d38f22838752140b48303210e30ec79b4027804e0a6415041698c120972013c0c5073e07040148131057e4aec15482bd0232066c07b816919e6009c16a95370d8643b40f181c3039e) (q (ReplayFast.packedGroup 6 0xa040188277082e056477681f08063002414080ad000e140c1a08031014202de7c880b3899e26f46028c871c49028620b8277050202b4018842f000e00142969509004a0c740048f91206a3f9c4bd89bd180a389463583c50c9a02845a14031801202b414080af1bb210bc15482770a5e0cfc1ab80b307a6001c8ce83a105d60ba436180f9001200c481a8fe72096189c7f940b384160262057c281015a001c44e40ad8ce2021402884770502164c33883d3005a0212053c0091cca3c644018f228147222c5568de918a9026600480a3208d0216140827700ad01a6004905b183a01a45d24071838a00fa034c0091f69019e004904a80bf0024824403f80562a1c01f8b7880af00241a6404d8012407a024c0091d320024691404194f62cac0608ad915ca017c56f403780e200aa008c3b507f10026008825b00120a82008c31504ee0a3c004803704b60044020804d000e0af4024404d80120af47d44049a25e06547f18ecf249501060da828f00220104003803728fa09dc0b4882110de0134034868900120c0c0428048809b06d43048009006e096c79d8f27217e013424388af0322492c840404d801200dc12d8f3b217e22ec2148e968083002418c803704b60c947d58a25060623447844011862a0a3c13b8009006e096c0088041000e44bc0ca8fe3037a351a020c09100233964004c011057a0024008c01105320102004c01105320134008800904ee0c6400f83d31faa0c6401b825b1f3a3a240de80ae803b25e4207801d084100f6015831703a5002e1748d2d05d5002602681b5002200dc480800906ba0d5c0bd818d09d2359c114803d0aba14bc02b80e5001635043c8811b0b82128a005c52f000a007c01b83190015015eac295bf05da17849f4403d809a00241ab835d002200540ac8901003e00dc12d83190aa100560bd84e9031a08a46b381b5085e1e4432c8099023600543b584a2802b291425b85b280130134008801f006e096c480919d0a060aa413b8389002a001402b835f001200f420b852129a60c640538b430e1a1b7c669845118c500f600280110a060d0400f80370a7649c48ad839f0156002e12a872c80130c74008801f006e096c480919d02d220843f88819112a474c21787910a7611d426f84ed063200f40e082430b223de43618fcf0992002c00480c700ce3c5a01ec005036a0e9c02284a305ca0b8c1ba8373066229342e0887d013200f442340ab98d630144de8e250d6a19d202bc1b50022007c4808a1d06b21c7c2a3852d03fa13a4030831900ae0f8c7e740578e0e001401b825b233a06d497e83a706c2015c12a80a680c31e643c8815717fa293425140579e2e3e94b8c8fda808b046c0ab8d3f0b8a34aa00ac04d0022007c01b825b120246740b4881923a60aa413b8061002a0d7c29f8539063a0cbc21792712232456c844955f07420e7c3e38247088e08a405684b501ce534c02b831900cd00560da8011003e00dc12d8901233a05a441087f10a061c1c50e83591b964b6402281c1073e0ba413482eb002a11d42f091ed082e10bc18c80a71e2e512c7d240a792fa3c6c30f8f9a808b06d41d38b6706c20f9402240a3874e50545b3406784d63e72030c04d0022007c01b825b120246740b488190f960aa41a08565149a01841af853f0a720cc4197842f09be14048ad839f29a6077c08b8e8880c300440da801f006e096c480919d02d220843f88707143a0d6438f806104160704bb28af9091a09a425a84b708ea0c640768e631e1e3c5a030c01102d22074473881924261d441d08af9091a09a425484b508ea0c6420d8112809b004414c804c807b12dc522402780560fd40014011862a00f4013828f04ee00443448066807b00f4008806080cf00dc0674061800e010618a8988807b009c1478068804f0044013804104b64bdc0cd80a5006e0974410831510de4e847664027862a4a1a008c03d00c22fd42f481fd276a001c008828f021234e401b839f074204b47b68cbb24e6112c0134061807a001c008867100220d641ab8277051e00f40038037025a52241d2839f2a6e05b42f4802788260fcc3964011807a0aa4013801100c22fd49da94bb06c2105c97b806680c3009c0518417007a11dc008810904f6557415e92f700c201bc1b0806680c3001c09692bb00c233cc12496770191019e34482bd00cd028e0138011007a52eca9b837106c24bdc15e806712320c3c0b74027807a001c01b844b004d019e18780a6804f00f40038119004e1a240594027806e0c3c76180c50856019a008c03d000e028c01393b506c20dc40088689057a197497b827b0396029e84790f12e323d0a008c03d000e028c01393b517ea1b3c0fe801124e60e7c0964011807a028c00384770022197401b943d061e0dda013c65d04f65574091969f00d6009c0d540a3811a00f204bcb0d267e2c92034c0371bc500f615e80690d1200f2034c04d007a0a3c0da825b00d210a4a694069806e48dc48c403d809a025c1478069007a492c13b83191f3100f6026831904ee01a412d8037007a06d40cd825d1032025c52e8f9923a6016c310826b063a07f47e082a9043e3e7a04bc03706323a1a042c70f218100de146803680e7365c3dd8403046256e2024d0c11e6e50448314037817e0a3401b80770109011678a8fd92e323e8a00cc0190306) (ReplayFast.packedGroup 6 0x243018243007a0494b38805113c229ba013c2810002005401380e11922002c004901f073230fa013c00900020074140824b2505002e0048281007e55a401a800b0a0600fc00a801d0682009c0048033000e0a0444e80490b221e441c04049850e0d64274400b807e00540008035003a002414086030206002c022c92b29125b84028837d17d617740a9841280170e7c140800906b2180c0058178807f00041a0802b007e024c01f8001002a00d41408389003a0af402285652576012404b4045873e011401884a70191011600480e1009a24aca4481d900a20df470d8e6d2c9a157c022404d913a0d640054045821a0bbc828403f807e001c00a80350002148c15e839f051603841a0835912e100fe00a9753006b0a0400e801500020d7c13b8035073e14fc004816d1646411201ac0090002005400e8035007e001c13b835f05020af414587690a7657f4198832f0a0255a41f880250a060f4c01586a9001200ac21681611d3100fe00482810c06002413b835f05020e7c0b695472cee59c40fc83e303fe413201ac01d04ee0d7c1408015000200d41d2839f0a7e0024648831d02da2c8c74d905320aa3fa42fc86df042900d600280010e59007600e801500ca409200ec35d002a0e94000801502521cb200ac281003a005401a804516ed00d600e8035022a005400083b8806b007400a8001050200d401f80050a7e011401e403f8002005400e8281006a00fc022c009203e001c3018499200e400c2158e8e807f002401a901f1b02477c090820d01021914336403d8012407c090820d08560ca201ac3410056079c7b28b6b000a009401f8397155227a44f58c452c5a229a00ec015025a0024140801500020d0401a8045009a007428180b6803b0d64140803d0f82007201ec3a70552017c3a68b8b16ce00f202fc0090146180a026c009002a0a0401a80450002001415e83a7009a55a400485230f8a22741b98a1d00c20e02026c7c5003901160048281002a00041a08045000a14fc5a480ab1f250116004801506be0c7401a838904ee0a040008341057a0e9c1b08025009a140c0558e7b1f2e3e547c18f07008a067a026c009045a05e416a805f076e38940268f9480bf002442e885f108a23dc18d80d5180901360048e7b08563e4a00ec009020600740bc40459e4219948ea8f5c806b00240008281002a19d47c84015802a00d400380450422378a022c2810682000400a8025007e01341cb8c3e806b00540008035008a0a042b440458502017c000802b0682024c00483410002005401a815924de09dc012803f010601141558f7f16d6407a022c031008a01340e280a680bf0a040048015000200147b2901e806b0d0410880091942407c033802b006a140c01982c9052a009401f83971552075c62240358012328480f8f65022a019c012803f072e0ca46bb8c44802b00240008281002a001c01a81390c0500d615e8281006a00c413b805e806b000409c801586ba002404282812ad202141ab8281000201a405780150742002c44e401580660d5c14080b90416005496c8b67006902e628182810682072472240af815e05e41d0800a815f05e4051c20b067a00f2034c08506ae0a0400082bd00d213a444e40698aba091400280a3074e0d0442a80d7113a0dd403480090b822ff41c0406980560b5496c80690c8a31845638cd919a22e8c605823b1099028e004926f020605e45fb85e924a50216051800100560d0404980848147000400285088127140c0a24083800201d67b2804c80cf00141088f6480bf05640f84057874e1d1c4b2403d8012414474e842b20ad00d60048198806300247764001851a015c05782810012015c00380310682000401e8eed088a0fc413b80c9041208e425384a110f6185c01a805f09620e143bc889c80bf159449380a2806b00240038eed082e011406482090a060d041af95df063a295c03380930346017c01a82cf1f1500f6004800100ae001c8ce85030062105c2178277007a0f846ec80750172149c00487071fce3a648259049113a40d4310892f09b2020c46b911323a6087c015800303ae536a05cc41706be0c7405c40758b223fc44348075026d00f601880571c3e001c281803d0a5a00248258b770712059c11340b98a72137c0048fe70c9a40d201ec00106be0c7402b8277085e105c1a080091fce412c81a8831095200f2000c00900ae001c8ce82771bb214cc018800902b2105c7f38e992092000432440578172015c15e82810775028e015800324ca245c05188bc80af112c0188281017659dc1f080cb04ee015c22480852a1600241be83e1025e5934a448355125607cc1ef8e6d08f202fc95d80bc817f128c91383852e9d02f680f838317f5015e02b837d017902ee0048281006202e413b805700a20df4a859489025e041405d80bd1cda02fc95d901f022a47845fd40bf80123b541c6832d208d02f6004835f0af6411205dd7532be61e3c9e540b980120a04018806504ee0d32059c39907162a9a056c00716ed00c60568031015f0af4050c007204900c61408030808b0024b24919d1cf63e0c7cb8f951e0e3e3414b8454806302b40038b77001202b40038503082e0d0414080af05aa0aa401880a101723bb4222812b094202cc0029509008a0e9a05cc009233a39ec7cb8f071f1a03ac7c240a18012)))) (q (q (ReplayFast.packedGroup 6 0x76c0498291010d00360078001004a004c281800d014a140c001c3890005003600985030002029400780130316076c0478291011214ac00480010032005c1aa800c803300243e0822f060d005e00780130316076c0478291011200241d381b9001b00341834013801e0004b48800f008e23aa007c00f000a002400e872c801f009c00e8009001e0a4403b92f70002022401282790032005c01d84fb1eca2dac191874300920a9400940178012007401283ed001e09e403b80010712005c00a80498056284490b83512aba2aa426380fa8033003c00492f702fa05c400c800f003a00241f6802505220004026401d800200744eb40278a06003c13c802500ee00040138015134202c407d93da804f00248cb401d801e03bc007818502e205f408c827900120a4403b92f70002009c00c802500020e24154801c804f06140b897630272024a00ec01d004e01cc21280f2804f268405893db0f7614441188c60803b03140428051134202c49ed82cb0805003e0248007001e007c048800f003e002497b819b00020124003883302b2016c115805d004e284423a801c80b7003c004827b29760004024800700b6465469b955d07ad016e02480650012003c06f83ed004a00ac354863b07121afc62688fb188a23146bb85be801f012400380010012003c04a80a106fa4874149400f8092001c004800100b608ac007405b801200940008049000e019402d803b012e0c8a02dc0490012001c000802507da01361c48097002d012600089d6808f05fc048403f80561aa46269507188900ee1f6912f00ce012438a80168053007c0484027848a4d0c67f40178056311c1188aba8027009400080091f7201c4034401180e618bc079400f94220052000c1b5051e0002004c00905220042004c017001e00a400892f7004e0a148d3827b0212002415581072b49002600b80110052197497b801f001e009c14280a504f600940048b01234e042432d8655059224ac0d94009a34e0b540cd841701b2017c0338083009a004c63280092a761d749d080dd18a224a4433886d0d5217542ec866523a6235416886e527a6167c41e40278022003c0148218802f00441428029001e004404d8833139e056400f92f70336469c084865b04f6004c00b806f27060db200bc0110cba4892009c41701b2017c041804d00123d2a007c011050a00ec08c8389002200a432e801f0c764bdc15482bd04f6009400b800f055a004c0028927189a011a009c0110052197458082f1004a00ec00382bd003e4bdc00980270259004e53f82ad1b2e004c01f4047ab7200fa007c0f70336105c06c805f010602640348055039a01341e1824f105e03ac04e887100b6003a00bc01104f600ec15e801f25ee066c014865d02b2011c00b83a100c604240a6922480c701bc17482a0802f4bdc008801f0052066c15e827b02b2011c01d80070cba20cc208865b0caa0aa41d3836f08ee3db400b922504560bc41bc8e72808f105c06c808301323d2c026403b856e275c014c28f0023004401492f70002023201cd2f70071004697b80110002011caf6403980021ca2019d57707320e5c5724029a5ee00e44a380288027004c49395b90afe053a014d2f70002004401982b9005100ce97b8032805300ec00082831d86004422582750051010e1418ec3225e010c7a0805321c50026004806281430024081409f8012083a04cc009021d025e004821c812b00243014093801228b2048c0092a7d021e004950c810b00247f4408380124032039c009203101b6004901680d3002478f40678012402a030c0091d21017e004901a80ab00247f6405180123fd2026c0091fc101260049020807b00247668163204100e60088039007a001c023c30b028500f6b7e8011000200f41418197008e11dc8d84045868603c201ec01100020cd4b8d4039802200f401c40439d8644bc8718d0521b63af4128403d800200ee28195eb018900e60008043032e00440f58033054e43740ee81488067000400a4011802200ec0008729057a004401d800100860a0c03b8389012a2c040128035000a034c0488033004f07bcb3b80270c4500ce13c8865006500d653f80dd00e60ab2019c3a7053a0ce43cb87ec80230adc0008011005b001c4eb40118022000400283890e5200b41498263004a00541568a7f1b2e00fc35480dd12b256e2016c0010896065c1e9803880230adc0048001057a004401680070a6614b4293803300aa0a4c24a8eed088a3c342e9826d01920de425380cd09420d5452684b313c900ce003919d0e0e0004019402d80021ca4008c2bd07120004008802d0a0600d4012803d002a00fe156813314fd00f6b2480070a06004c20b8159002a1c2404f806d07fa00ac0438231076a317201ac001009500b6225801100020f4c01e8293004a098c0168034807b0044000819708220df404c81d5171500d600483890cae087453d80dd169e2d4c86f8b1a80230004008852f128e0052008c44b0002487c11589d72576014423b819c8007000c008802a806710bc00a80091d3241247c890350bf65132013c0090186049a00ec0091d86403c5ad900c802b00248094001851a0002005c0092089000600580a105020024013800b003a00043018103002a011401e40158012009c301800b003a00540008033169200f443f8d468067) (ReplayFast.packedGroup 6 0x9413a82a7001200345b494e10022088406f800f1b6900461a883432b8a5a7c1d8400f945e477c5a2800f073a31d44fe8a01027d003e5c28991131a04fa006c2850375002e0128003056e0004004800b001a003c5d888e8801f00240008003056e0094005800d050a09d415382b90576003c6128f650022249c009400f99221b7c0074013801200ac64887af004a000c15382b7184a0e64a708c4513d62aa44f48c43027d003e1418ec31e8244bc871906900a600bc01b832121b50036015827515ee2c9caae81151922004c3d7800d14f22c3459283990cbd0036493802b0d520d3c62289eb155227a413e920100f1002e0018285054e0ae415b828300020024007800500163b0c0068015010200cc0088b0a802b00148ef801101662ad41c98a9e8023090c597804f2569002e185801500060a0c15b800b14fe000413a8b012aba009406e8011055a1aa415c826104be0aec15380b5001e0014142912f0c8a2d5c58d8177186e1a1c599846108be0da200ac00305060adc1858ecc80230d3c1a9808118ce3b341848016801f002c0018285056e0a0c0008009124e0054761800d001e2ec4008801908162c6c42b8b1880330e5c63b83b300462b8a008c92701020044b168ab301a22a12008c39718ee0ecc54787171519003e001828300020054761800b001e004458981ac802b249c0058025000609d415b800100122c04156801914fe365caae86a9010258cc5918b1b12fe260c453962b07162c22005c00304be0a1415382b905760adc1418001001204540058013002a3b0c006801b01020074564401b8066006c585401d87260e648ef8a9f0037090c70c92b4802b045400a801b069e4bc200dcb1d06862c0a00bc50d027900560dd8283073a04741218ca1223a16440f480c880270a1439a400b80060adc08a802505060004493800b1d86003c0088a7b163a2d445aa80dd0d5205ac1e5401181022b4c4aa8ab4801f00240008003056e0a1400682831d86249c01282a707320e4c0078b0b08162c644b4896d0832004c53d400f87320204556400d8506071c761400b80060adc08a825f004a09841428275054e0ae415d82830002002c006800f00222c741a1810116050046040834f1569003e006892700060adc08a8025054e00240078a7b00220e641c98b0b08162c644b4896d0832004ea708193114d0046006800f14f601ec03f802501ba00240008003056e0aec15c82a704ea0a14130825f001607044938115050644bc109801108162c644b68a2f1702300435492010c86075c7d888bd293e1e74926884f09de069436482d28023000c15b828504ea0ae4141800102022bf2007c00d0002000c15b82bb05720a9c13a828504c2009412f800b05060204085400d8002000c15b82bb05720a9c13a828504c2009412f800b022a0a0c766800d001e29ec5858b1d16a24fac3ee850324e9003e1a78c71156a144c0ad400d80060adc1418ecd061200041538275004a249c08a800907320e4c0068a2f001e29ec5858b1908320374a7081930805003e51f8513026a0804045400d8006097c1428275056e00044088c1b0df61b347b480210c6a46b41fb400b822a0a0c005800f1d9a084c0068164801f477c6da8033061228bc07f400b822a0a0c005800f23be0204019400f850604540058927042600340078b1715b215dc4038418801f29ec49387b32c562bf498a8c35169a1b3405a80411c26118459a400d810205741a28f771f75002e766839923be36d4019839d0a260782001c009001a000400180150022002497b800b000a003464880030002048c57b805f006e003c033801306661aca007c0090002002c0088003001a048c57b802b000a324497b805f0d0a003c33f8037057a0aa4034801700a9003e0078082802f027422a82b110ce07049038759074d005659380148027019c036876100bd0036000804b0019003e00f8728801b00440488291013d002e0048003001e00345a4800a801f000c007800d801a00940018001001200440098115002e00ac648801b0732311455482030769006e033803d0035005e008800d0006000400b801c802700440068003124e4bdc012800100120e2415e82a90026007457b805f00c2015433287290c76007c018808312521d6c01f401d80520a4c6fd80a080270e240088003124e00940008009002e00ac00980110071006e0158a7909f22c3200bc06b0e51004e31d82f1189a006a008c0010059003601280030002002403b829104f2004c0068017003214f4033910300225574b168399072e25245d883b280330ab46cb8a7f16020374aae8b230805005e0568013871201dc012800300020024006803527c5003e004853e801b000c13c8077004a00040068503001e022c00a400f800600040048eda801b0a4401c4003801a003c00080090026000c00287c5048a14c4054812300ba3d9403e81db2f1623ac419833b0f5211d43f681cb183d000e009800d001e0004004800303d60062001c00f002e140c00980250002000a00bc01300120034007850b002e006608a8074802f004c000813b004a0034007800925ee0e2400b87290d5a18ec2b2803e802f0aa41c48013001e000409d850b004a00340048cbb0c7609ec01f969f0aca015a009c00f00020a442d1400d801e0004004800d0f8a0914298846b01c6)) (q (ReplayFast.packedGroup 3 0x3408a80db1421003e141800f1422480c003822a801f091414185311a26291c1a4400d80060adc1418001001607ac00480051eca3b34648802500561aa412f826104ea0a9c15c82bb01be003490b8a11240202d41b6889b08c6259499f8c0c801b037c004802b02b21c1cb4f8111008a31144f589e900b22de2002c00305060adc0008285000a0844b22400580060a0c15b8001001607ac012828504ea0aec0068005022a037c007801101b6268405886a92c663182008c003056e045400282830002002c0f58025054e0d441cb95c31756501c6ae81d0801f000c15b82830012063a006c00305060adc000800b03d6) (q (ReplayFast.packedGroup 1 0xaec15b82830002002413a8285001605640f58005001a010c7b28b6b280e20cc0039292801b00140018283056e000400581eb04be09d415d8009001e) (ReplayFast.packedGroup 0 0x182a70572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33699 : (runProg 6 (evenMask 217) (s33699,get4 s33699 0) p33699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h42 h58 h84 h86 h88 h104 h106 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R Z7220 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),(R Z4551 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,(R Z5622 u120 120),Z1798,Z1798⟩,⟨(R u58 (R u49 Z2546 49) 58),(R (R Z6505 u40 40) u104 104),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨Z159,Z3663,Z7390,Z159⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4750 u72 72),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1934,Z5759,Z1934,Z1934⟩,⟨Z2756,Z6735,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z424 1),Z3843,(R (R Z7667 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R u26 Z1296 26),Z4989,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z6878,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z604,Z4114,Z7815,Z604⟩,⟨Z1495,(R Z5143 u96 96),Z1495,Z1495⟩,⟨(R Z2374 u42 42),Z6188,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3237 63),Z7034,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7243,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4618,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1827,(R (R Z5665 u42 42) u106 106),Z1827,Z1827⟩,⟨(R u49 Z2598 49),Z6558,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3719,(R (R Z7471 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1973 u104 104),(R Z5786 u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2806,Z6762,Z2806,Z2806⟩⟩,⟨⟨(R u26 Z473 26),Z3885,(R (R Z7705 u40 40) u104 104),(R u26 Z473 26)⟩,⟨Z1355,(R (R Z5014 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2273,(R (R Z6003 u40 40) u104 104),Z2273,Z2273⟩,⟨Z3117,Z6906,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z621 15),Z4174,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2400 u106 106),Z6222,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3258 127),Z7074,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,Z7270,(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1865 u104 104),(R Z5711 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2658,(R (R Z6634 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨Z262,Z3760,Z7594,Z262⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2029,(R (R Z5819 u42 42) u106 106),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),Z6820,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3978 u72 72),(R (R Z7741 u40 40) u104 104),(R u15 Z525 15)⟩,⟨Z1394,(R (R Z5040 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2295,Z6058,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6971,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨Z1659,(R (R Z5455 u87 87) u96 96),Z1659,Z1659⟩,⟨Z2492,Z6320,Z2492,Z2492⟩,⟨(R u127 Z3291 127),Z7131,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7321,(R u1 Z104 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4710 u120 120),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1901,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1901,Z1901⟩,⟨Z2700,Z6702,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7639,(R u15 Z320 15)⟩,⟨Z1261,(R Z4918 u120 120),Z1261,Z1261⟩,⟨Z2191,(R (R Z5849 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u58 (R u26 Z2980 26) 58),(R (R Z6849 u40 40) u104 104),(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨Z581,(R (R Z4040 u72 72) u120 120),(R (R Z7777 u40 40) u104 104),Z581⟩,⟨Z1447,(R Z5116 u96 96),Z1447,Z1447⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨Z3197,Z6999,Z3197,Z3197⟩⟩,⟨⟨Z708,(R (R Z4488 u42 42) u106 106),Z708,Z708⟩,⟨Z1751,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2527 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,Z7225,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),Z4576,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1809,Z1809⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6516,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R u84 Z175 84),Z3670,Z7418,(R u84 Z175 84)⟩,⟨(R u84 Z1011 84),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1944,(R (R Z5769 u42 42) u106 106),Z1944,Z1944⟩,⟨(R Z2776 u22 22),(R (R Z6741 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R (R Z7671 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1300 26),Z5000,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2249,Z5970,Z2249,Z2249⟩,⟨(R u58 Z3073 58),Z6888,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z608,Z4138,(R (R Z7824 u40 40) u104 104),Z608⟩,⟨Z1500,(R Z5147 u96 96),Z1500,Z1500⟩,⟨Z2382,Z6196,Z2382,Z2382⟩,⟨(R u63 Z3244 63),Z7041,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R (R Z7250 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z757 79),(R Z4640 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,Z5686,Z1834,Z1834⟩,⟨(R u113 Z2621 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R (R Z7571 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4849 u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1977,Z5795,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6790,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z506 u90 90),Z3922,(R (R Z7712 u40 40) u104 104),(R Z506 u90 90)⟩,⟨Z1364,Z5020,Z1364,Z1364⟩,⟨Z2277,Z6012,Z2277,Z2277⟩,⟨(R Z3121 u122 122),Z6913,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4182,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5187 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6256,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7096,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R (R Z7275 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z811,(R (R Z4670 u42 42) u106 106),Z811,Z811⟩,⟨(R Z1869 u104 104),(R Z5716 u96 96),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2670 u20 20),(R (R Z6640 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u86 Z281 86),Z3764,(R (R Z7605 u40 40) u104 104),(R u86 Z281 86)⟩,⟨(R u86 Z1127 86),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2107 u42 42),Z5837,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2927 49),Z6829,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4002 u72 72),Z7746,(R u79 Z544 79)⟩,⟨Z1400,Z5045,Z1400,Z1400⟩,⟨Z2304,Z6070,Z2304,Z2304⟩,⟨(R u127 Z3164 127),Z6982,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,(R (R Z4442 u42 42) u106 106),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5464 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2502 u104 104),Z6328,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,(R (R Z7138 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z7332,(R u65 Z118 65)⟩,⟨(R Z940 u20 20),Z4720,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1913,(R Z5742 u96 96),Z1913,Z1913⟩,⟨(R u49 Z2719 49),Z6719,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z354,Z3814,(R (R Z7645 u40 40) u104 104),Z354⟩,⟨(R Z1282 u90 90),(R Z4956 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,(R Z5857 u120 120),Z2214,Z2214⟩,⟨(R u63 Z3019 63),Z6854,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z588,(R Z4077 u96 96),Z7782,Z588⟩,⟨Z1468,(R Z5127 u96 96),Z1468,Z1468⟩,⟨Z2351,(R (R Z6142 u40 40) u104 104),Z2351,Z2351⟩,⟨Z3217,Z7011,Z3217,Z3217⟩⟩,⟨⟨Z713,(R Z4513 u96 96),Z713,Z713⟩,⟨(R Z1760 u106 106),Z5597,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2531 113),Z6444,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z7183,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7230,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4590,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,(R Z5650 u120 120),Z1814,Z1814⟩,⟨(R u113 Z2571 113),Z6536,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z182,Z3686,(R (R Z7427 u40 40) u104 104),Z182⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4767 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1958,(R (R Z5773 u42 42) u106 106),Z1958,Z1958⟩,⟨Z2787,Z6752,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R (R Z7690 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2259,Z5986,Z2259,Z2259⟩,⟨(R u58 Z3086 58),(R (R Z6894 u40 40) u104 104),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z612,(R Z4147 u96 96),(R (R Z7830 u40 40) u104 104),Z612⟩,⟨(R u26 Z1506 26),Z5153,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2389,Z6204,Z2389,Z2389⟩,⟨(R u127 Z3250 127),(R (R Z7046 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z7255,(R u1 Z37 1)⟩,⟨(R u15 Z761 15),(R (R Z4653 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1847,(R (R Z5691 u42 42) u106 106),Z1847,Z1847⟩,⟨(R u113 Z2632 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3738,Z7578,(R u65 Z238 65)⟩,⟨(R u86 Z1109 86),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2015,(R (R (R Z5799 u42 42) u106 106) u120 120),Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6809,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z3946 u42 42) u106 106),(R (R Z7716 u40 40) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨Z1371,Z5025,Z1371,Z1371⟩,⟨Z2287,Z6022,Z2287,Z2287⟩,⟨(R u63 Z3127 63),(R (R Z6925 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4340 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5191 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6268 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z7102,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7283,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4682 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R Z5723 u96 96),Z1885,Z1885⟩,⟨Z2681,(R (R Z6646 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z291,Z3771,(R (R Z7615 u40 40) u104 104),Z291⟩,⟨(R Z1153 u24 24),(R Z4899 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2125,(R (R Z5841 u42 42) u106 106),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6836,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4022 u42 42) u72 72) u106 106),(R (R Z7752 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u26 Z1407 26),Z5053,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2326,Z6084,Z2326,Z2326⟩,⟨Z3177,Z6988,Z3177,Z3177⟩⟩,⟨⟨Z694,Z4452,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5479 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2509 49),Z6342,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R (R Z7153 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R (R Z7346 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u84 Z953 84),Z4730,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1922,(R Z5749 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2738 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3826,Z7650,(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R Z4964 u87 87),Z1287,Z1287⟩,⟨Z2219,Z5862,Z2219,Z2219⟩,⟨(R u63 Z3031 63),(R (R Z6864 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z593,Z4092,Z7794,Z593⟩,⟨Z1478,Z5134,Z1478,Z1478⟩,⟨Z2358,Z6152,Z2358,Z2358⟩,⟨(R Z3225 u122 122),(R (R Z7018 u40 40) u104 104),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z717,(R (R (R Z4528 u42 42) u96 96) u106 106),Z717,Z717⟩,⟨Z1765,(R Z5604 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2537 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z7193,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7235,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R (R Z4596 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1820,Z1820⟩,⟨Z2594,(R (R Z6544 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨Z194,Z3701,(R (R Z7446 u40 40) u104 104),Z194⟩,⟨Z1038,(R Z4828 u72 72),Z1038,Z1038⟩,⟨Z1969,Z5779,Z1969,Z1969⟩,⟨(R u86 Z2797 86),(R (R Z6757 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z459,Z3879,Z7695,Z459⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R Z5009 u96 96) u120 120),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R Z2263 u42 42),Z5994,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3105,Z6901,Z3105,Z3105⟩⟩,⟨⟨Z616,(R (R Z4162 u42 42) u106 106),Z616,Z616⟩,⟨(R u26 Z1513 26),Z5164,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2396 u106 106),Z6210,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3254 127),Z7058,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z7261,(R u1 Z41 1)⟩,⟨(R u15 Z765 15),(R (R Z4659 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1858,(R Z5706 u120 120),Z1858,Z1858⟩,⟨Z2645,Z6622,Z2645,Z2645⟩⟩,⟨⟨Z249,Z3746,Z7585,Z249⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2024 u104 104),Z5807,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u24 24),Z6815,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3963 u120 120),Z7736,(R u15 Z517 15)⟩,⟨Z1389,(R (R Z5036 u42 42) u106 106),Z1389,Z1389⟩,⟨(R Z2291 u106 106),Z6042,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3139 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R Z5441 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2476 u40 40),Z6302,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3271 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,Z7288,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4696,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1894,Z1894⟩,⟨(R u84 Z2688 84),Z6660,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,Z7630,(R u15 Z302 15)⟩,⟨(R u26 Z1238 26),(R Z4910 u96 96),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2133 u106 106),(R (R Z5845 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z2966 58),Z6843,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z565,(R Z4030 u72 72),Z7763,Z565⟩,⟨(R u84 Z1429 84),(R (R Z5091 u87 87) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2330,Z6102,Z2330,Z2330⟩,⟨(R u58 Z3189 58),(R (R Z6994 u40 40) u104 104),(R u58 Z3189 58),(R u58 Z3189 58)⟩⟩,⟨⟨Z703,Z4466,Z703,Z703⟩,⟨Z1735,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2518 49),Z6416,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z7168,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3649,(R (R Z7378 u40 40) u104 104),Z146⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4741 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1930,(R (R Z5754 u42 42) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2745 113),Z6729,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3830,(R (R Z7660 u40 40) u104 104),Z406⟩,⟨(R u58 (R u26 Z1292 26) 58),Z4982,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2236,(R (R Z5926 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3050 127),Z6869,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z600,Z4108,(R (R Z7801 u40 40) u104 104),Z600⟩,⟨Z1483,(R Z5138 u96 96),Z1483,Z1483⟩,⟨Z2368,Z6176,Z2368,Z2368⟩,⟨(R Z3229 u122 122),Z7028,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z721,(R Z4546 u96 96),Z721,Z721⟩,⟨Z1788,(R (R Z5610 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2542 49),Z6478,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z7215,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,Z7222,(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R (R Z4561 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,(R (R Z5632 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2547 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3665,Z7411,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4756 u72 72),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1941,Z5760,Z1941,Z1941⟩,⟨Z2761,Z6736,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R (R Z7668 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z4990,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2242,Z5962,Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z6879,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z605,Z4115,(R (R Z7818 u40 40) u104 104),Z605⟩,⟨Z1496,(R Z5144 u96 96),Z1496,Z1496⟩,⟨Z2376,Z6190,Z2376,Z2376⟩,⟨(R u63 Z3238 63),Z7037,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z7244,(R u65 Z29 65)⟩,⟨(R u79 Z752 79),(R (R Z4624 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨(R u49 Z2608 49),Z6564,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3721,(R (R Z7472 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),(R Z4845 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z1974 u104 104),Z5788,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2808 63),Z6783,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u26 Z476 26),Z3886,Z7707,(R u26 Z476 26)⟩,⟨Z1356,Z5015,Z1356,Z1356⟩,⟨Z2274,(R (R Z6004 u40 40) u104 104),Z2274,Z2274⟩,⟨(R Z3118 u122 122),Z6907,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4178 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R (R Z5176 u42 42) u106 106),Z1536,Z1536⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7078,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R (R Z7272 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1866 u104 104),(R Z5712 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2659,(R (R Z6635 u40 40) u104 104),Z2659,Z2659⟩⟩,⟨⟨Z269,Z3761,(R (R Z7598 u40 40) u104 104),Z269⟩,⟨(R u86 Z1119 86),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2083,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2083,Z2083⟩,⟨Z2912,(R (R Z6822 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3992 u72 72) u87 87),Z7743,(R u15 Z531 15)⟩,⟨(R u26 Z1395 26),(R (R Z5041 u42 42) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2300,Z6060,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6972,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z680,Z4424,Z680,Z680⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2493,(R (R Z6322 u40 40) u104 104),Z2493,Z2493⟩,⟨(R u127 Z3293 127),Z7132,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z7322,(R u65 Z115 65)⟩,⟨Z917,(R Z4712 u120 120),Z917,Z917⟩,⟨Z1905,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1905,Z1905⟩,⟨(R u49 Z2706 49),Z6713,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,Z7641,(R u79 Z341 79)⟩,⟨Z1273,Z4919,Z1273,Z1273⟩,⟨Z2197,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2197,Z2197⟩,⟨(R u58 (R u26 Z2983 26) 58),Z6851,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨Z585,(R Z4042 u72 72),(R (R Z7778 u40 40) u104 104),Z585⟩,⟨Z1464,Z5117,Z1464,Z1464⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨Z3201,(R (R Z7002 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z709,(R Z4502 u120 120),Z709,Z709⟩,⟨Z1754,(R Z5495 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2528 113),Z6428,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z7177,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7227,(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R Z4578 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1810,(R (R Z5636 u42 42) u106 106),Z1810,Z1810⟩,⟨(R u49 Z2551 49),Z6522,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z176,Z3680,Z7420,Z176⟩,⟨(R u84 Z1012 84),(R Z4764 u72 72),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1955,(R (R Z5770 u42 42) u106 106),Z1955,Z1955⟩,⟨(R Z2777 u22 22),Z6746,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7683,(R u65 Z441 65)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z5001,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2250,Z5972,Z2250,Z2250⟩,⟨Z3079,Z6889,Z3079,Z3079⟩⟩,⟨⟨Z609,Z4142,(R (R Z7825 u40 40) u104 104),Z609⟩,⟨(R u26 Z1501 26),Z5148,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2383,Z6198,Z2383,Z2383⟩,⟨(R u63 Z3247 63),Z7042,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7252,(R u65 Z34 65)⟩,⟨Z758,Z4646,Z758,Z758⟩,⟨Z1838,(R (R Z5688 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2622 113),Z6580,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3730,Z7573,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4850 u72 72) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1999 u40 40),(R (R Z5796 u42 42) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2824 63),Z6806,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z507 u106 106),Z3923,(R (R Z7713 u40 40) u104 104),(R Z507 u106 106)⟩,⟨Z1366,(R (R Z5022 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2278,Z6014,Z2278,Z2278⟩,⟨Z3122,Z6914,Z3122,Z3122⟩⟩,⟨⟨Z643,Z4183,Z643,Z643⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5188,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6260,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7097,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R (R Z7276 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4672 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1870 u104 104),(R (R (R Z5718 u42 42) u96 96) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2671 u20 20),(R (R Z6642 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z282,Z3765,(R (R Z7612 u40 40) u104 104),Z282⟩,⟨Z1141,(R Z4890 u72 72),Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R (R Z5838 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),Z6830,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4006 u72 72) u96 96),(R (R Z7749 u40 40) u104 104),(R u79 Z545 79)⟩,⟨Z1401,Z5046,Z1401,Z1401⟩,⟨Z2314,(R (R Z6074 u40 40) u104 104),Z2314,Z2314⟩,⟨(R u127 Z3165 127),Z6984,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,(R (R Z4444 u42 42) u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2503,Z6332,Z2503,Z2503⟩,⟨Z3318,(R (R Z7145 u40 40) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R (R Z7336 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R Z941 u20 20),(R Z4722 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1918,(R Z5746 u96 96),Z1918,Z1918⟩,⟨(R u113 Z2727 113),Z6721,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z364,Z3816,Z7647,Z364⟩,⟨(R Z1283 u90 90),(R (R (R Z4959 u42 42) u87 87) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2215,Z5858,Z2215,Z2215⟩,⟨(R u63 Z3024 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z589,(R Z4078 u96 96),Z7784,Z589⟩,⟨Z1469,Z5128,Z1469,Z1469⟩,⟨Z2352,(R (R Z6143 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3219,Z7012,Z3219,Z3219⟩⟩,⟨⟨Z714,(R Z4515 u96 96),Z714,Z714⟩,⟨Z1761,(R Z5598 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2533 113),Z6450,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7186,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R (R Z7231 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R (R Z4593 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z5653 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2573 113),Z6540,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3688,Z7429,(R u84 Z183 84)⟩,⟨(R u84 Z1020 84),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1959,Z5775,Z1959,Z1959⟩,⟨(R u86 Z2788 86),Z6753,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,Z7692,(R u65 Z450 65)⟩,⟨(R u26 Z1305 26),(R Z5006 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2260,Z5988,Z2260,Z2260⟩,⟨(R u58 Z3087 58),Z6896,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z613,Z4154,Z7834,Z613⟩,⟨(R u26 Z1507 26),Z5155,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2390,(R (R Z6206 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z7048,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,Z7257,(R u1 Z38 1)⟩,⟨(R u15 Z762 15),(R (R Z4654 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,(R (R Z5692 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2634 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R (R Z7581 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u86 Z1111 86),(R (R Z4857 u72 72) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2016,(R (R Z5800 u42 42) u106 106),Z2016,Z2016⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6811 u40 40) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3954,Z7724,(R (R Z511 u90 90) u106 106)⟩,⟨Z1376,Z5027,Z1376,Z1376⟩,⟨Z2288,Z6024,Z2288,Z2288⟩,⟨(R u63 Z3128 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4341 u42 42) u87 87) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5192,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z7104,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,Z7284,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4686,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R Z5724 u96 96),Z1886,Z1886⟩,⟨(R u84 Z2682 84),(R (R Z6647 u40 40) u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u86 Z293 86),Z3773,(R (R Z7616 u40 40) u104 104),(R u86 Z293 86)⟩,⟨(R Z1154 u24 24),(R Z4900 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,(R (R Z5842 u42 42) u106 106),Z2128,Z2128⟩,⟨(R u113 Z2956 113),Z6839,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7759,(R u79 Z556 79)⟩,⟨(R u26 Z1410 26),(R Z5054 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2327,Z6090,Z2327,Z2327⟩,⟨(R u58 Z3182 58),Z6990,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z695,(R Z4458 u120 120),Z695,Z695⟩,⟨Z1712,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R (R Z7154 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z7354,(R u65 Z130 65)⟩,⟨(R Z969 u87 87),(R Z4733 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1923,(R (R Z5750 u96 96) u120 120),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6726,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3827,(R (R Z7653 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1289 26),(R Z4965 u87 87),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2223,(R Z5869 u120 120),Z2223,Z2223⟩,⟨(R u63 Z3037 63),(R (R Z6865 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z594,(R (R Z4094 u42 42) u106 106),(R (R Z7798 u40 40) u104 104),Z594⟩,⟨Z1479,(R Z5135 u120 120),Z1479,Z1479⟩,⟨Z2362,Z6154,Z2362,Z2362⟩,⟨(R Z3226 u122 122),(R (R Z7019 u40 40) u104 104),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z718,(R Z4534 u96 96),Z718,Z718⟩,⟨Z1770,(R (R Z5605 u96 96) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2538 113),(R (R Z6467 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R (R Z7195 u40 40) u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7236,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4612 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R Z5659 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2595 49),Z6548,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3703,Z7450,(R u1 Z199 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z4831 u42 42) u72 72) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1970,(R Z5783 u120 120),Z1970,Z1970⟩,⟨(R u86 Z2798 86),Z6759,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u26 Z462 26),Z3880,(R (R Z7698 u40 40) u104 104),(R u26 Z462 26)⟩,⟨(R u26 Z1309 26),(R Z5010 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2264 u42 42),Z5996,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3107,Z6902,Z3107,Z3107⟩⟩,⟨⟨Z617,(R (R Z4163 u42 42) u106 106),Z617,Z617⟩,⟨Z1516,(R (R Z5172 u42 42) u106 106),Z1516,Z1516⟩,⟨(R Z2397 u106 106),Z6212,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),Z7059,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z7262,(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R (R Z4660 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1859,Z5707,Z1859,Z1859⟩,⟨Z2647,Z6624,Z2647,Z2647⟩⟩,⟨⟨Z251,Z3756,Z7588,Z251⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4866 u72 72),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5814 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6816,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z518 15),Z3967,Z7737,(R u15 Z518 15)⟩,⟨Z1390,(R (R Z5037 u42 42) u106 106),Z1390,Z1390⟩,⟨(R Z2292 u106 106),Z6050,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3140 63),Z6966,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4348 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,(R Z5446 u87 87),Z1629,Z1629⟩,⟨Z2477,Z6304,Z2477,Z2477⟩,⟨(R u63 Z3272 63),(R (R Z7121 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,Z7290,(R u1 Z91 1)⟩,⟨Z864,(R Z4700 u120 120),Z864,Z864⟩,⟨Z1896,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1896,Z1896⟩,⟨(R u84 Z2689 84),Z6676,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3795,Z7633,(R u15 Z305 15)⟩,⟨(R u26 Z1239 26),Z4911,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2134 u106 106),(R (R Z5846 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 (R u26 Z2969 26) 58),Z6844,(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨Z567,(R Z4032 u72 72),Z7764,Z567⟩,⟨Z1430,(R Z5094 u87 87),Z1430,Z1430⟩,⟨Z2342,Z6104,Z2342,Z2342⟩,⟨(R u58 Z3194 58),Z6996,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z704,(R Z4470 u96 96),Z704,Z704⟩,⟨(R Z1736 u42 42),(R (R (R Z5490 u42 42) u87 87) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7170,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z148,Z3651,(R (R Z7379 u40 40) u104 104),Z148⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1931,Z5755,Z1931,Z1931⟩,⟨Z2750,Z6731,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),Z3831,Z7662,(R u1 Z408 1)⟩,⟨(R u26 Z1293 26),(R (R Z4984 u42 42) u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2237,Z5954,Z2237,Z2237⟩,⟨(R u127 Z3051 127),Z6871,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z601,(R Z4110 u120 120),Z7808,Z601⟩,⟨Z1490,(R Z5139 u96 96),Z1490,Z1490⟩,⟨(R Z2369 u42 42),Z6182,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3232 63),Z7029,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z722,(R Z4547 u96 96),Z722,Z722⟩,⟨Z1789,Z5615,Z1789,Z1789⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6482,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3397,Z7216,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,Z7223,(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R (R Z4563 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,(R (R Z5633 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2548 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3666,Z7412,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4757 u72 72) u96 96),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1942,(R (R Z5761 u42 42) u106 106),Z1942,Z1942⟩,⟨Z2764,Z6737,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R (R Z7669 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z4991 u96 96),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2247,Z5964,Z2247,Z2247⟩,⟨(R u127 Z3063 127),Z6881,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z606,Z4116,(R (R Z7820 u40 40) u104 104),Z606⟩,⟨Z1497,(R (R Z5145 u96 96) u120 120),Z1497,Z1497⟩,⟨Z2377,Z6192,Z2377,Z2377⟩,⟨(R u63 Z3241 63),Z7038,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7245,(R u65 Z30 65)⟩,⟨(R u79 Z753 79),Z4634,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1832,Z5671,Z1832,Z1832⟩,⟨(R u49 Z2609 49),Z6572,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3725,Z7567,(R u65 Z221 65)⟩,⟨(R Z1075 u87 87),(R Z4847 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1975,(R (R Z5789 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u63 Z2811 63),Z6784,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z486,(R Z3895 u72 72),Z7708,Z486⟩,⟨Z1361,Z5017,Z1361,Z1361⟩,⟨Z2275,Z6006,Z2275,Z2275⟩,⟨(R Z3119 u122 122),(R (R Z6910 u40 40) u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4180 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),(R (R Z5177 u42 42) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6228,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7079,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R (R Z7273 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),(R (R Z4666 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1867 u104 104),(R Z5713 u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2664,(R (R Z6636 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R Z270 u22 22),Z3762,Z7600,(R Z270 u22 22)⟩,⟨(R u86 Z1120 86),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2099,(R (R Z5821 u42 42) u106 106),Z2099,Z2099⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6824,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3998 u72 72),Z7744,(R u79 Z539 79)⟩,⟨(R u26 Z1397 26),Z5043,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2301,Z6062,Z2301,Z2301⟩,⟨(R u127 Z3162 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,(R Z4426 u96 96),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5462 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2499,(R (R Z6323 u40 40) u104 104),Z2499,Z2499⟩,⟨(R u127 Z3296 127),Z7134,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R (R Z7325 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z934,Z4716,Z934,Z934⟩,⟨Z1906,(R Z5739 u96 96),Z1906,Z1906⟩,⟨(R u49 Z2707 49),Z6714,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3811,Z7643,(R u79 Z344 79)⟩,⟨Z1274,Z4920,Z1274,Z1274⟩,⟨Z2198,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2198,Z2198⟩,⟨(R u58 (R Z2986 u42 42) 58),Z6852,(R u58 (R Z2986 u42 42) 58),(R u58 (R Z2986 u42 42) 58)⟩⟩,⟨⟨Z586,(R Z4046 u72 72),(R (R Z7779 u40 40) u104 104),Z586⟩,⟨Z1465,Z5123,Z1465,Z1465⟩,⟨Z2348,Z6128,Z2348,Z2348⟩,⟨Z3211,Z7006,Z3211,Z3211⟩⟩,⟨⟨Z710,Z4506,Z710,Z710⟩,⟨Z1757,(R Z5497 u87 87),Z1757,Z1757⟩,⟨(R u113 Z2529 113),Z6432,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,Z7179,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,Z7228,(R u1 Z15 1)⟩,⟨(R u15 Z741 15),Z4582,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,(R (R Z5637 u42 42) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2568 113),Z6526,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3682,Z7423,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4765 u72 72) u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1956,(R (R (R Z5771 u42 42) u106 106) u120 120),Z1956,Z1956⟩,⟨(R Z2778 u22 22),Z6749,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,Z7688,(R u65 Z446 65)⟩,⟨(R u26 Z1302 26),(R Z5002 u96 96),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2251,Z5980,Z2251,Z2251⟩,⟨(R u58 Z3082 58),Z6891,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨Z610,(R Z4145 u96 96),(R (R Z7827 u40 40) u104 104),Z610⟩,⟨Z1503,(R (R Z5150 u42 42) u106 106),Z1503,Z1503⟩,⟨Z2384,Z6200,Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7043,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7253,Z35⟩,⟨(R u15 Z759 15),(R (R Z4650 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1839 u40 40),(R (R Z5689 u42 42) u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2623 113),Z6584,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7574,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2001 u40 40),(R (R Z5797 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2826 63),Z6807,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z3931 u96 96),(R (R Z7714 u40 40) u104 104),(R (R Z508 u90 90) u106 106)⟩,⟨Z1369,Z5023,Z1369,Z1369⟩,⟨Z2285,Z6016,Z2285,Z2285⟩,⟨(R Z3123 u122 122),Z6915,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4186,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5189,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6264,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z7098,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z7278,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4674,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5721 u96 96),Z1871,Z1871⟩,⟨(R Z2672 u20 20),(R (R Z6643 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u86 Z283 86),Z3767,(R (R Z7613 u40 40) u104 104),(R u86 Z283 86)⟩,⟨Z1142,(R Z4892 u72 72),Z1142,Z1142⟩,⟨Z2121,(R (R Z5839 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R (R Z6832 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4014 u72 72),(R (R Z7750 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1404,(R Z5051 u120 120),Z1404,Z1404⟩,⟨Z2318,(R (R Z6075 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,Z4446,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5471 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2504 u104 104),Z6336,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,Z7150,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7343,(R u65 Z127 65)⟩,⟨(R u84 Z951 84),(R Z4724 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1919,(R (R Z5747 u96 96) u120 120),Z1919,Z1919⟩,⟨(R u113 Z2731 113),Z6722,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3817,Z7648,(R Z374 u24 24)⟩,⟨(R Z1285 u90 90),(R Z4960 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6861,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z590,(R Z4079 u96 96),Z7788,Z590⟩,⟨Z1470,Z5129,Z1470,Z1470⟩,⟨Z2356,(R (R Z6144 u40 40) u104 104),Z2356,Z2356⟩,⟨Z3223,Z7014,Z3223,Z3223⟩⟩,⟨⟨Z715,(R Z4522 u96 96),Z715,Z715⟩,⟨(R Z1762 u106 106),(R Z5599 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2534 113),Z6452,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,Z7190,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7233,(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R (R Z4594 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z5654 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2577 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3697,(R (R Z7437 u40 40) u104 104),(R u84 Z187 84)⟩,⟨Z1023,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z1023,Z1023⟩,⟨Z1967,Z5777,Z1967,Z1967⟩,⟨(R u86 Z2789 86),Z6754,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z7693,(R u65 Z452 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5007 u96 96),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2261,Z5990,Z2261,Z2261⟩,⟨Z3091,Z6897,Z3091,Z3091⟩⟩,⟨⟨Z614,Z4158,Z7846,Z614⟩,⟨Z1510,Z5156,Z1510,Z1510⟩,⟨Z2394,(R (R Z6207 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u127 Z3252 127),Z7050,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R (R Z7258 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R (R Z4656 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1853,Z5697,Z1853,Z1853⟩,⟨(R u113 Z2635 113),Z6608,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3742,Z7583,Z244⟩,⟨(R u86 Z1112 86),(R (R Z4858 u72 72) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2019,(R (R Z5801 u42 42) u106 106),Z2019,Z2019⟩,⟨Z2860,Z6813,Z2860,Z2860⟩⟩,⟨⟨Z512,Z3955,Z7728,Z512⟩,⟨Z1381,Z5032,Z1381,Z1381⟩,⟨(R Z2289 u106 106),Z6030,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3136 63),Z6959,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1619,(R (R Z5432 u87 87) u96 96),Z1619,Z1619⟩,⟨Z2454,Z6280,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z7105,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z7285,Z87⟩,⟨(R u113 (R u65 Z853 65) 113),Z4690,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1892,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1892,Z1892⟩,⟨(R u84 Z2683 84),(R (R Z6648 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R Z295 u72 72),Z3774,Z7624,(R Z295 u72 72)⟩,⟨Z1235,(R Z4903 u72 72),Z1235,Z1235⟩,⟨(R Z2130 u106 106),(R (R Z5843 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6840,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4026 u72 72),Z7760,(R u79 Z557 79)⟩,⟨Z1413,(R Z5055 u120 120),Z1413,Z1413⟩,⟨Z2328,Z6094,Z2328,Z2328⟩,⟨Z3185,Z6992,Z3185,Z3185⟩⟩,⟨⟨Z697,(R Z4460 u120 120),Z697,Z697⟩,⟨(R Z1733 u42 42),(R Z5487 u87 87),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7155 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R (R Z7355 u40 40) u104 104),Z139⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4738 u72 72),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1924,(R (R Z5751 u96 96) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z6727,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,Z7655,(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1290 26),(R Z4980 u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨(R u127 Z3045 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z595,(R (R Z4096 u42 42) u106 106),(R (R Z7799 u40 40) u104 104),Z595⟩,⟨Z1480,Z5136,Z1480,Z1480⟩,⟨Z2363,Z6158,Z2363,Z2363⟩,⟨Z3227,(R (R Z7020 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨Z719,(R Z4538 u96 96),Z719,Z719⟩,⟨Z1783,(R Z5606 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2540 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7197,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7239,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4614,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R (R Z5660 u96 96) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2596 49),Z6552,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,Z7458,(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),(R Z4836 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1971 u104 104),Z5784,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u86 Z2799 86),Z6760,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u26 Z465 26),Z3881,Z7700,(R u26 Z465 26)⟩,⟨Z1341,(R Z5011 u96 96),Z1341,Z1341⟩,⟨(R Z2266 u42 42),Z6000,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3114,Z6904,Z3114,Z3114⟩⟩,⟨⟨Z618,(R (R Z4164 u42 42) u106 106),Z618,Z618⟩,⟨(R u26 Z1519 26),(R (R Z5173 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2398,Z6216,Z2398,Z2398⟩,⟨(R u127 Z3256 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,Z7263,(R u1 Z43 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4661 u42 42) u106 106) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1860,(R Z5708 u96 96),Z1860,Z1860⟩,⟨Z2652,(R (R Z6631 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z258,Z3758,(R (R Z7590 u40 40) u104 104),Z258⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4869 u42 42) u72 72) u106 106),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5815 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6818,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3974 u72 72),Z7738,(R u15 Z519 15)⟩,⟨Z1392,(R (R Z5038 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2293,Z6052,Z2293,Z2293⟩,⟨(R u127 Z3151 127),Z6968,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4352 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5447 u42 42) u87 87) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2478 u40 40),Z6308,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3273 63),Z7123,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,Z7297,(R u1 Z92 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4702,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1899,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1899,Z1899⟩,⟨(R u84 Z2693 84),Z6678,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3797,(R (R Z7636 u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R u26 Z1241 26),(R (R Z4914 u42 42) u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2135,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2135,Z2135⟩,⟨(R u58 (R u26 Z2972 26) 58),Z6845,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨Z579,(R Z4034 u72 72),Z7766,Z579⟩,⟨(R u84 Z1440 84),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2343,Z6108,Z2343,Z2343⟩,⟨(R u58 Z3195 58),Z6997,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z706,Z4478,Z706,Z706⟩,⟨(R Z1737 u42 42),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2525 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,Z7173,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z152,Z3658,(R (R Z7380 u40 40) u104 104),Z152⟩,⟨(R u84 Z1005 84),(R Z4747 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1932,Z5757,Z1932,Z1932⟩,⟨Z2753,Z6732,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z415 1),Z3832,Z7663,(R u1 Z415 1)⟩,⟨(R u26 Z1294 26),Z4987,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2238,Z5956,Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z6875,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z602,(R Z4112 u120 120),Z7810,Z602⟩,⟨Z1491,(R Z5140 u96 96),Z1491,Z1491⟩,⟨(R Z2370 u42 42),Z6184,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3233 63),Z7031,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z723,(R Z4549 u96 96),Z723,Z723⟩,⟨Z1796,Z5616,Z1796,Z1796⟩,⟨(R u49 Z2544 49),Z6486,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7217,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z7224,(R u1 Z7 1)⟩,⟨(R u15 Z734 15),(R (R Z4564 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,(R (R Z5634 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u58 (R u49 Z2549 49) 58),(R (R Z6508 u40 40) u104 104),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R Z167 u20 20),Z3668,Z7413,(R Z167 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4758 u72 72),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1943,(R (R Z5768 u42 42) u106 106),Z1943,Z1943⟩,⟨Z2767,Z6738,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R (R Z7670 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R u26 Z1299 26),(R (R Z4995 u42 42) u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2248,Z5968,Z2248,Z2248⟩,⟨Z3071,Z6884,Z3071,Z3071⟩⟩,⟨⟨Z607,Z4118,(R (R Z7823 u40 40) u104 104),Z607⟩,⟨Z1499,(R Z5146 u96 96),Z1499,Z1499⟩,⟨Z2378,Z6194,Z2378,Z2378⟩,⟨(R u63 Z3242 63),Z7040,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7248,(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R Z4638 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1833,(R (R Z5673 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u49 Z2610 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3726,Z7568,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4848 u72 72),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z1976 u104 104),Z5794,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6786 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z496,Z3903,Z7710,Z496⟩,⟨Z1362,Z5019,Z1362,Z1362⟩,⟨Z2276,Z6008,Z2276,Z2276⟩,⟨(R Z3120 u122 122),Z6912,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z632 15),Z4181,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5179,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7080,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R (R Z7274 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4668 u42 42) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1868,(R Z5715 u96 96),Z1868,Z1868⟩,⟨Z2668,(R (R Z6639 u40 40) u104 104),Z2668,Z2668⟩⟩,⟨⟨(R Z272 u22 22),Z3763,Z7602,(R Z272 u22 22)⟩,⟨(R u86 Z1121 86),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2104 u42 42),(R (R Z5822 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6826,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4000 u72 72),Z7745,(R u79 Z543 79)⟩,⟨(R u26 Z1398 26),(R Z5044 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,Z6064,Z2303,Z2303⟩,⟨(R u127 Z3163 127),Z6977,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4434,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5463 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2501 u104 104),(R (R Z6324 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7135,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z7330,(R u65 Z117 65)⟩,⟨Z935,Z4718,Z935,Z935⟩,⟨Z1911,(R Z5741 u96 96),Z1911,Z1911⟩,⟨(R u49 Z2718 49),Z6718,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3813,Z7644,(R (R Z349 u72 72) u87 87)⟩,⟨Z1280,(R (R Z4955 u87 87) u96 96),Z1280,Z1280⟩,⟨Z2212,(R (R Z5852 u42 42) u106 106),Z2212,Z2212⟩,⟨Z3018,Z6853,Z3018,Z3018⟩⟩,⟨⟨Z587,(R Z4064 u87 87),(R (R Z7780 u40 40) u104 104),Z587⟩,⟨Z1467,Z5126,Z1467,Z1467⟩,⟨Z2350,Z6136,Z2350,Z2350⟩,⟨Z3213,(R (R Z7009 u40 40) u104 104),Z3213,Z3213⟩⟩,⟨⟨Z712,Z4510,Z712,Z712⟩,⟨(R Z1759 u106 106),(R Z5504 u87 87),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2530 113),Z6442,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R Z7181 u40 40) u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z7229,(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4584,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,Z5648,Z1813,Z1813⟩,⟨(R u113 Z2570 113),Z6534,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3684,Z7424,(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4766 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1957,(R (R Z5772 u42 42) u106 106),Z1957,Z1957⟩,⟨(R Z2779 u22 22),Z6751,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,Z7689,(R u65 Z447 65)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z5003 u96 96),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2252,Z5984,Z2252,Z2252⟩,⟨(R u58 Z3085 58),Z6892,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z611,(R Z4146 u96 96),(R (R Z7828 u40 40) u104 104),Z611⟩,⟨Z1504,Z5152,Z1504,Z1504⟩,⟨Z2388,Z6202,Z2388,Z2388⟩,⟨(R u127 Z3249 127),Z7044,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7254,(R u1 Z36 1)⟩,⟨(R u15 Z760 15),(R (R Z4652 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1846,Z1846⟩,⟨(R u113 Z2624 113),Z6588,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7576,(R u65 Z237 65)⟩,⟨(R u86 Z1107 86),(R (R Z4855 u72 72) u96 96),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2002 u40 40),(R (R Z5798 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),Z6808,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3939,(R (R Z7715 u40 40) u104 104),(R (R Z509 u90 90) u106 106)⟩,⟨Z1370,Z5024,Z1370,Z1370⟩,⟨Z2286,Z6018,Z2286,Z2286⟩,⟨Z3124,Z6919,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4320 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5190 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6266 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z7281,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4676,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R (R Z5722 u96 96) u120 120),Z1873,Z1873⟩,⟨(R Z2673 u20 20),(R (R Z6644 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u86 Z290 86),Z3769,(R (R Z7614 u40 40) u104 104),(R u86 Z290 86)⟩,⟨(R Z1150 u24 24),(R Z4893 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2122,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6834,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4018 u72 72),(R (R Z7751 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u26 Z1406 26),Z5052,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2319,(R (R Z6076 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3175,Z6987,Z3175,Z3175⟩⟩,⟨⟨Z693,Z4450,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5474 u42 42) u87 87) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2505 u104 104),Z6338,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,(R (R Z7152 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7344,(R u65 Z128 65)⟩,⟨(R u84 Z952 84),(R Z4726 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1920,(R Z5748 u96 96),Z1920,Z1920⟩,⟨(R u113 Z2732 113),Z6723,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3823,Z7649,(R Z375 u40 40)⟩,⟨(R Z1286 u90 90),(R Z4962 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2218,(R Z5860 u120 120),Z2218,Z2218⟩,⟨(R u63 Z3030 63),(R (R Z6863 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z591,Z4084,Z7791,Z591⟩,⟨Z1471,(R (R Z5131 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2357,Z6148,Z2357,Z2357⟩,⟨(R Z3224 u122 122),(R (R Z7017 u40 40) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z716,(R (R (R Z4526 u42 42) u96 96) u106 106),Z716,Z716⟩,⟨(R Z1763 u106 106),(R (R (R Z5601 u42 42) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2535 113),Z6464,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z7192,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7234,(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R (R Z4595 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,(R Z5655 u96 96),Z1818,Z1818⟩,⟨(R Z2593 u122 122),(R (R Z6543 u40 40) u104 104),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R Z189 u72 72),Z3699,Z7444,(R Z189 u72 72)⟩,⟨Z1037,(R (R Z4827 u72 72) u96 96),Z1037,Z1037⟩,⟨Z1968,Z5778,Z1968,Z1968⟩,⟨Z2796,Z6755,Z2796,Z2796⟩⟩,⟨⟨Z455,Z3875,Z7694,Z455⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z5008 u96 96),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2262,Z5992,Z2262,Z2262⟩,⟨Z3096,Z6898,Z3096,Z3096⟩⟩,⟨⟨Z615,(R (R Z4161 u42 42) u106 106),Z7849,Z615⟩,⟨(R u26 Z1512 26),(R (R Z5158 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2395 u106 106),(R (R Z6208 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3253 127),Z7051,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,Z7260,(R u1 Z40 1)⟩,⟨(R u15 Z764 15),(R (R Z4657 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1854,Z5700,Z1854,Z1854⟩,⟨(R u113 Z2636 113),Z6612,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3745,Z7584,Z247⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4859 u72 72),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2022,Z5803,Z2022,Z2022⟩,⟨Z2870,Z6814,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z513 15),Z3959,(R (R Z7734 u40 40) u104 104),(R u15 Z513 15)⟩,⟨Z1388,Z5034,Z1388,Z1388⟩,⟨(R Z2290 u106 106),Z6036,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3137 63),Z6961,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4343 u42 42) u87 87) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5436 u42 42) u87 87) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2475 u40 40),Z6300,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),Z7107,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7287,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4694,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1893,(R Z5731 u96 96),Z1893,Z1893⟩,⟨Z2687,Z6656,Z2687,Z2687⟩⟩,⟨⟨Z300,Z3793,Z7625,Z300⟩,⟨(R u26 Z1236 26),Z4908,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2131 u106 106),(R (R (R Z5844 u42 42) u106 106) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2961 u122 122),(R (R Z6841 u40 40) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z562,(R Z4028 u72 72),Z7761,Z562⟩,⟨(R u84 Z1428 84),Z5056,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨(R u58 Z3188 58),Z6993,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z702,Z4462,Z702,Z702⟩,⟨(R Z1734 u42 42),(R (R (R Z5488 u42 42) u87 87) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R (R Z7156 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z7377 u40 40) u104 104),Z141⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4740 u72 72) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1929,(R Z5752 u96 96),Z1929,Z1929⟩,⟨(R u113 Z2744 113),Z6728,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,Z7657,(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1291 26),Z4981,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2235,(R Z5872 u120 120),Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z599,Z4102,(R (R Z7800 u40 40) u104 104),Z599⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨Z2364,Z6172,Z2364,Z2364⟩,⟨(R Z3228 u122 122),Z7027,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z720,(R (R Z4542 u96 96) u120 120),Z720,Z720⟩,⟨Z1786,(R Z5607 u96 96),Z1786,Z1786⟩,⟨Z2541,Z6474,Z2541,Z2541⟩,⟨Z3394,Z7199,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R (R Z7241 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4617,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1826,(R Z5661 u96 96),Z1826,Z1826⟩,⟨(R u49 Z2597 49),Z6556,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R (R Z7469 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),(R (R Z4838 u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1972 u104 104),Z5785,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2800 u120 120),Z6761,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u26 Z471 26),Z3882,Z7702,(R u26 Z471 26)⟩,⟨Z1343,Z5012,Z1343,Z1343⟩,⟨(R Z2268 u42 42),(R (R Z6002 u40 40) u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3116,Z6905,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z619 15),Z4170,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1534 86),(R (R Z5174 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2399 u106 106),Z6218,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3257 127),Z7072,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,(R (R Z7265 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1864,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1864,Z1864⟩,⟨Z2653,(R (R Z6632 u40 40) u104 104),Z2653,Z2653⟩⟩,⟨⟨Z260,Z3759,Z7592,Z260⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2028 u104 104),(R (R Z5818 u42 42) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6819,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3976 u72 72),Z7739,(R u15 Z524 15)⟩,⟨Z1393,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1393,Z1393⟩,⟨(R Z2294 u106 106),Z6054,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3152 127),Z6969,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,(R (R Z4360 u87 87) u120 120),Z669,Z669⟩,⟨(R Z1631 u24 24),(R (R Z5454 u87 87) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2479 u40 40),Z6312,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3274 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R (R Z7300 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4706,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1900,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1900,Z1900⟩,⟨(R Z2694 u120 120),Z6684,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3799,Z7638,(R u15 Z309 15)⟩,⟨(R u26 Z1245 26),Z4917,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2189,(R (R Z5848 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u58 (R u26 Z2978 26) 58),Z6846,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨Z580,(R (R Z4038 u72 72) u120 120),(R (R Z7776 u40 40) u104 104),Z580⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5098 u87 87),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2344,Z6118,Z2344,Z2344⟩,⟨(R u58 Z3196 58),Z6998,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z707,(R (R Z4486 u42 42) u106 106),Z707,Z707⟩,⟨Z1750,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2526 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,Z7175,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z154,Z3661,(R (R Z7381 u40 40) u104 104),Z154⟩,⟨(R u84 Z1006 84),(R Z4749 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1933,(R Z5758 u120 120),Z1933,Z1933⟩,⟨Z2755,Z6733,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z423 1),Z3842,Z7665,(R u1 Z423 1)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z4988 u120 120),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z6876,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z603,Z4113,Z7813,Z603⟩,⟨Z1494,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1494,Z1494⟩,⟨(R Z2373 u42 42),Z6186,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3234 63),Z7032,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4550 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1797,(R (R Z5618 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u49 Z2545 49),Z6496,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,Z7218,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33699 ok33699)
