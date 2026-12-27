import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32987 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440943) (lf 90117) (lf 90117)) (node (lf 1564827) (lf 9297861658262689251352) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 1004418177973239864) (lf 1630403) (lf 1630403)) (node (lf 62129722712109) (lf 127557442535506) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 2885787659) (lf 3195235) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 101164197019656) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 9003074065242245660740) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677893651) (lf 963877532842246168) (lf 1677893651) (lf 1677893651)) (node (lf 31339772796967) (lf 12482887738) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 93468420816916) (lf 51133398278219) (lf 51133398278219)) (lf 16846315707)) (node (node (lf 7969822190145161576584) (lf 981891933365026870) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124557991190806554) (lf 1004410478438940684) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852630117) (lf 101166478721066) (lf 7852630117) (lf 7852630117)) (lf 8658034785))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 6509830161) (lf 10201464856) (lf 6509830161) (lf 6509830161)) (node (lf 1777863) (lf 1004423676336767044) (lf 1777863) (lf 1777863)) (node (lf 7584210991) (lf 9003001997752602951730) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740152582155) (lf 3375473) (lf 24740152582155) (lf 24740152582155)) (node (lf 1053944578930204810) (lf 92365419823144) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7852417093) (lf 8117450172732132589576) (lf 7852417093) (lf 7852417093)) (lf 2039929)) (node (node (lf 3691192343) (lf 13087604776) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 917582) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 7748434233061047418900) (lf 6510321755) (lf 6510321755)) (lf 139105067245789)) (node (node (lf 14698111123) (lf 981902379597906006) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 1004423673115541524) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986798631) (lf 101167015591986) (lf 7986798631) (lf 7986798631)) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 15302230148) (lf 1116976278525444120) (lf 15302230148) (lf 15302230148)) (node (lf 50033081278475) (lf 1098993765584617535) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679251) (lf 9002956965054864048184) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 11543642156) (lf 1433647) (lf 1433647)) (node (lf 12544308438262308438036) (lf 9002677717688710758412) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 136905775456473)) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279021593) (lf 16912449648) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 8707745989688981749780) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 85837127663781805736280076) (lf 83569326358544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 864795044787617948) (lf 1004423674591936554) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 62129454227497) (lf 120958627840056) (lf 62129454227497) (lf 62129454227497)) (lf 3522833))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981128999046) (lf 117658213859356) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1941725) (lf 9002641686692668473352) (lf 1941725) (lf 1941725)) (node (lf 9224480056519836713138) (lf 9002983988851651575868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 107213658325008) (lf 1204243) (lf 1204243)) (node (lf 63225878470707) (lf 119858445107246) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288983) (lf 8707709956493916209164) (lf 6510288983) (lf 6510288983)) (lf 9187586568371679461560)) (node (node (lf 119307280507029) (lf 14631329882) (lf 119307280507029) (lf 119307280507029)) (node (lf 1116998273120780456) (lf 1117012562409160794) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106994141370981130044981282) (lf 108862791794726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056431)) (node (node (lf 8117414157133615939724) (lf 14362001424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705601568) (lf 14496235583) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255283307) (lf 118760409858116) (lf 8255283307) (lf 8255283307)) (lf 3473695)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 9150341748868272947224) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 1062972119954849848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144620) (lf 127557845188696) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033517067) (lf 3178857) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 105564391079976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113218) (lf 118756383326216) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896951) (lf 8560262143176444936274) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182728842672787832836) (lf 1116999920173121560) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424767508519) (lf 12483166266) (lf 65424767508519) (lf 65424767508519)) (node (lf 104575551798932480008470554) (lf 103364025614356) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2072701)) (node (node (lf 1946378251) (lf 107214866595898) (lf 1946378251) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 1004423672578670604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 111062083518506) (lf 16443580645) (lf 16443580645)) (lf 8657838145))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 12953329817) (lf 7084387477402337886232) (lf 12953329817) (lf 12953329817)) (node (lf 1777861) (lf 1004418178912763974) (lf 1777861) (lf 1777861)) (node (lf 16040943791) (lf 7748515317645549535288) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 9150548923247225389096) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852499033) (lf 7969939270536971042824) (lf 7852499033) (lf 7852499033)) (lf 66528305946681)) (node (node (lf 5838659591) (lf 1135014319756378152) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 14362083414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 8117396136133673811988) (lf 6241869853) (lf 6241869853)) (lf 141304224719069)) (node (node (lf 8043618171440365453450) (lf 119859854442586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227884572) (lf 14966636582) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15638257863) (lf 115460666966066) (lf 15638257863) (lf 15638257863)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 6715371533333206204444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 1098997064119550015) (lf 14698504331) (lf 14698504331)) (node (lf 8255332435) (lf 8560280143281303289912) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 7084369473998944649260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 101164465455116) (lf 48934106488855) (lf 48934106488855)) (lf 141303956283609)) (node (node (lf 31338296188949) (lf 12214255651) (lf 31338296188949) (lf 31338296188949)) (node (lf 11511308769138242289688) (lf 9298140903429819285568) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778319) (lf 7969939277134040809492) (lf 778319) (lf 778319)) (lf 1056879)) (node (node (lf 121506572230805) (lf 85768349646864) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898615964) (lf 14966734898) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 13282196226605860044840) (lf 107764756545596) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375385))) (node (node (node (lf 9740061028098481635332) (lf 3490139) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 136349911810076) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832672909) (lf 7231790284410349322248) (lf 14832672909) (lf 14832672909)) (node (lf 8121131109) (lf 7748542345840383574084) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570453523) (lf 107214597963792) (lf 5570453523) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 138550143057966) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 9002902897670079692812) (lf 53332287348761) (lf 53332287348761)) (lf 8389615731)) (node (node (lf 88520954912905) (lf 917539) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116998273120665752) (lf 122609640030271) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1876163) (lf 129753513033766) (lf 1876163) (lf 1876163)) (lf 2023647)) (node (node (lf 270351) (lf 16643981328) (lf 270351) (lf 270351)) (node (lf 141300197728417) (lf 14967079004) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181262891) (lf 134153572876356) (lf 7181262891) (lf 7181262891)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 2214830105) (lf 95667712540696) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 1004423675799896124) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 129757136912476) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 102815948431499) (lf 11275075624) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 134149546344456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 9003056058540317540434) (lf 16712130791) (lf 16712130791))) (node (node (lf 702645114753925252) (lf 13087506460) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 115458653700116) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366077)) (node (node (lf 6107127827) (lf 107214866874426) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 1004396185324437524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 129753781469226) (lf 16443547845) (lf 16443547845)) (lf 141304157634752))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 864774698855563288) (lf 417827) (lf 417827)) (node (lf 14564237449) (lf 1099000917913403462) (lf 14564237449) (lf 14564237449)) (node (lf 70926084186217) (lf 7969885253729721565240) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652997286160605188) (lf 3424633) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611234445) (lf 95669054717996) (lf 11611234445) (lf 11611234445)) (node (lf 7852466197) (lf 8707836055084459556872) (lf 7852466197) (lf 7852466197)) (lf 113643749955258445950943288)) (node (node (lf 12282175639) (lf 878301994438541356) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 14630518874) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 8707709960891962720276) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 18143888187405) (lf 136352529055840) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 1004421475300212774) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781959) (lf 129754318340146) (lf 16577781959) (lf 16577781959)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 9150341751067296202780) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810635) (lf 1062977068226936936) (lf 1810635) (lf 1810635)) (node (lf 16846332147) (lf 8117450201319434911804) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 94564443078700) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 115458116829196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905641107641)) (node (node (lf 48932092846089) (lf 12885450816) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107875993) (lf 1135012667536048192) (lf 101717107875993) (lf 101717107875993)) (node (lf 12986944728738600517664) (lf 9002956945263654748180) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 909375)) (node (node (lf 121506840682645) (lf 1116985074618007568) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 13154902084) (lf 516143) (lf 516143)) (node (lf 15638257833) (lf 118759872987196) (lf 15638257833) (lf 15638257833)) (lf 3522841))) (node (node (node (lf 11342520455) (lf 3375457) (lf 11342520455) (lf 11342520455)) (node (lf 12416524455) (lf 9150404801462079504412) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 8707529810309797806088) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 8560235113882099269700) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 136352529055760) (lf 14161191059) (lf 14161191059)) (node (lf 133602945163411) (lf 105565330604086) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901657) (lf 8707854071681992327180) (lf 8120901657) (lf 8120901657)) (lf 8255332443)) (node (node (lf 119307280490633) (lf 16643981379) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064422427) (lf 1004410478170505224) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990891) (lf 9002857875967457067046) (lf 1990891) (lf 1990891)) (lf 1827007)) (node (node (lf 86441664369572614215221262) (lf 105560632983568) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 15839256684) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 129755660517446) (lf 16040943819) (lf 16040943819)) (lf 3375401)))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 10201186328) (lf 2214797329) (lf 2214797329)) (node (lf 14430036103) (lf 1004411581708681284) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 134156257230956) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 129205167055019) (lf 864783492666884136) (lf 129205167055019) (lf 129205167055019)) (node (lf 5973368853) (lf 7969822176946659196936) (lf 5973368853) (lf 5973368853)) (node (lf 16577880247) (lf 9003074085033454960744) (lf 16577880247) (lf 16577880247))) (node (node (lf 85772108734596) (lf 107212853608476) (lf 85772108734596) (lf 85772108734596)) (node (lf 101717107957911) (lf 136352327729216) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 129752305074196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 10537361547) (lf 13087146062) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 1004410478975811604) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 7969885246033140170794) (lf 7449944167) (lf 7449944167)) (lf 3219847))) (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (node (lf 11544100996) (lf 1116976278525296664) (lf 11544100996) (lf 11544100996)) (node (lf 1908873) (lf 1099000918181838922) (lf 1908873) (lf 1908873)) (node (lf 1657395039200723048) (lf 8117477220718175928376) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537246853) (lf 3539321) (lf 10537246853) (lf 10537246853)) (node (lf 12684992653) (lf 11543363628) (lf 12684992653) (lf 12684992653)) (node (lf 7852302357) (lf 9003056017858387312648) (lf 7852302357) (lf 7852302357)) (lf 113643749955257345633878072)) (node (node (lf 12282159239) (lf 13087653934) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 917600) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 7748515297854340235284) (lf 14832853149) (lf 14832853149)) (lf 9445872513900345131228)) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557073053) (lf 12819185706) (lf 106115557073053) (lf 106115557073053)) (node (lf 1908841) (lf 108863999754296) (lf 1908841) (lf 1908841)) (lf 3375377))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722061) (lf 76974940848136) (lf 14832722061) (lf 14832722061)) (node (lf 16577880243) (lf 7969939299124273365052) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 107214866432035) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 100067235512366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 129751768203276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136904835801273)) (node (node (lf 84628054252200188107210760) (lf 14362001475) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136902151184553) (lf 9150566962934502342742) (lf 136902151184553) (lf 136902151184553)) (node (lf 843877) (lf 9003001981259928535060) (lf 843877) (lf 843877)) (lf 2105583)) (node (node (lf 121508719730837) (lf 12214255632) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 13557555274) (lf 1564847) (lf 1564847)) (node (lf 16712016041) (lf 134153036005436) (lf 16712016041) (lf 16712016041)) (lf 3490077))) (node (node (node (lf 11342651529) (lf 3490145) (lf 11342651529) (lf 11342651529)) (node (lf 12416524425) (lf 9150548916650155622428) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 9002758780282980319240) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 8560280149878373056580) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161240211) (lf 13087473688) (lf 14161240211) (lf 14161240211)) (node (lf 133053122240658) (lf 12214730806) (lf 133053122240658) (lf 133053122240658)) (node (lf 136903762043033) (lf 7231871355800711905300) (lf 136903762043033) (lf 136903762043033)) (lf 16980599019)) (node (node (lf 6789122479188201341064) (lf 16913031292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94902964506261946789871642) (lf 1099000913752653832) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 9002893904764476096550) (lf 1876069) (lf 1876069)) (lf 8658067569)) (node (node (lf 1564833) (lf 7516979216) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 1004418177570586674) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 129755928952906) (lf 15772246187) (lf 15772246187)) (lf 3244331))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 1826971) (lf 92369177608216) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 972882535221231672) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 129756465823826) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3228003) (lf 5033271307) (lf 5033271307)) (node (lf 32438747504683) (lf 95668786282536) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 103363220307976) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 9002956972751445442630) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329107) (lf 981891931351760920) (lf 1946329107) (lf 1946329107)) (node (lf 31339772796951) (lf 117660227125306) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072694859) (lf 7231889370199221420052) (lf 67626072694859) (lf 67626072694859)) (lf 16846250203)) (node (node (lf 7969822190145161560200) (lf 107214598307894) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399648939) (lf 1004411577950584844) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 103365502009386) (lf 7315693637) (lf 7315693637)) (lf 8658034753))) (node (node (node (lf 872488965) (lf 3326269) (lf 872488965) (lf 872488965)) (node (lf 6510092321) (lf 136349643374616) (lf 6510092321) (lf 6510092321)) (node (lf 1908935) (lf 1044942878508122180) (lf 1908935) (lf 1908935)) (node (lf 7449927759) (lf 7231970454783723536440) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957888523) (lf 3441009) (lf 24740957888523) (lf 24740957888523)) (node (lf 1053944579064422538) (lf 1116985074618318888) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5570600981) (lf 9002893888271801679880) (lf 5570600981) (lf 5570600981)) (lf 66528440295481)) (node (node (lf 5838675991) (lf 107213658636328) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 16643981390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 9002812830075578630164) (lf 68725987057755) (lf 68725987057755)) (lf 139105067245757)) (node (node (lf 12550627467) (lf 117660831187030) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 1062972117538930708) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 103366038880306) (lf 6912794663) (lf 6912794663)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 1116976278525575192) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 1099000918718709842) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 8560262128882793775160) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 3416479) (lf 1140973579) (lf 1140973579)) (node (lf 11142112669538808283150) (lf 136350985551916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262711091220) (lf 91268860657676) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 136905775456441)) (node (node (lf 48929945346069) (lf 981891932828155950) (lf 48929945346069) (lf 48929945346069)) (node (lf 11511056563710617518104) (lf 138555109113976) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 794719) (lf 9002893894868871446548) (lf 794719) (lf 794719)) (lf 9445872510601273245884)) (node (node (lf 85837127663781805736230924) (lf 756690501989793808) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898730668) (lf 1044940128319766570) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 66528037642281) (lf 127555697705016) (lf 66528037642281) (lf 66528037642281)) (lf 3227925))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 119857237147676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1810573) (lf 6124985639985762959368) (lf 1810573) (lf 1810573)) (node (lf 2007157) (lf 8707854098070271393852) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 107214061027344) (lf 3422724115) (lf 3422724115)) (node (lf 63225610002451) (lf 11677728814) (lf 63225610002451) (lf 63225610002451)) (node (lf 8120901719) (lf 7748515293456293724172) (lf 8120901719) (lf 8120901719)) (lf 9445854497302006923448)) (node (node (lf 101715094462601) (lf 786467) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120780440) (lf 1135026961187078234) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892581) (lf 115459861659686) (lf 1892581) (lf 1892581)) (lf 2056415)) (node (node (lf 8117414155484147122316) (lf 14630469648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705568800) (lf 14497079384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 120959433146436) (lf 7315742795) (lf 7315742795)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 94568200896536) (lf 1826959) (lf 1826959)) (node (lf 1876165) (lf 1099000916973879352) (lf 1876165) (lf 1876165)) (node (lf 13429788191944845590572) (lf 129756868477016) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 102816082665643) (lf 11274928168) (lf 102816082665643) (lf 102816082665643)) (node (lf 981902380672499858) (lf 120955406614536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 9002984000946279481426) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657363) (lf 1135014318682636312) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 136351925076026) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357961242) (lf 107762072190996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727732084845)) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 1062972117002059788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908965) (lf 118758665027626) (lf 1908965) (lf 1908965)) (lf 17249050873))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 105563922071704) (lf 9297996766251510611992) (lf 105563922071704) (lf 105563922071704)) (node (lf 1908933) (lf 1004421477447696454) (lf 1908933) (lf 1908933)) (node (lf 16040911023) (lf 7969876246530466807864) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 3539313) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 1116985074618466344) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241853461) (lf 8117513223126915891208) (lf 6241853461) (lf 6241853461)) (lf 70926621024313)) (node (node (lf 5838921751) (lf 11543085091) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 14362214486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 9002839851673342902292) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719037)) (node (node (lf 1286173) (lf 119859854573658) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696652828) (lf 1004410480183771174) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15638257831) (lf 118759201898546) (lf 15638257831) (lf 15638257831)) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 7084306414808068325404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 1099000919121363032) (lf 15772246155) (lf 15772246155)) (node (lf 8255332403) (lf 9003002001051137835064) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239499) (lf 3383707) (lf 3154239499) (lf 3154239499)) (node (lf 91277957943849737030778894) (lf 819749696624312364) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 103363488743436) (lf 65426781003847) (lf 65426781003847)) (lf 141303956283577)) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 105560633245760) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 8117513229723985657876) (lf 1827035) (lf 1827035)) (lf 1007735)) (node (node (lf 121508719730843) (lf 11274616848) (lf 121508719730843) (lf 121508719730843)) (node (lf 532543) (lf 12819300408) (lf 532543) (lf 532543)) (node (lf 13282196226605860028456) (lf 108864268189756) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408153))) (node (node (node (lf 9740061028098951421956) (lf 3539291) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 138548935098396) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906414733) (lf 7748299118475156291592) (lf 15906414733) (lf 15906414733)) (node (lf 13724936103172250681444) (lf 9002920942854914785348) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 13086867472) (lf 10134659219) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 864786791201767470) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882073) (lf 7969939272735994298380) (lf 66526426882073) (lf 66526426882073)) (lf 8389615723)) (node (node (lf 101715631349909) (lf 917571) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 1004384089891045384) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 134151559610406) (lf 1925351) (lf 1925351)) (lf 2023615)) (node (node (lf 221207) (lf 16912449552) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 15570821224) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040960235) (lf 115462009143366) (lf 16040960235) (lf 16040960235)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 2214830097) (lf 100065759117336) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 1044940129527726140) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 134155183489116) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 129205167038635) (lf 11275206696) (lf 129205167038635) (lf 129205167038635)) (node (lf 6241853523) (lf 7748434226463977652232) (lf 6241853523) (lf 6241853523)) (node (lf 16712130775) (lf 9003002018643323879512) (lf 16712130775) (lf 16712130775))) (node (node (lf 85772108734610) (lf 878301993364799516) (lf 85772108734610) (lf 85772108734610)) (node (lf 93696104730989123407855638) (lf 119859653066816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 118757188632596) (lf 121510733439131) (lf 121510733439131)) (lf 68727329235005)) (node (node (lf 6107127819) (lf 117660831105102) (lf 6107127819) (lf 6107127819)) (node (lf 1548349) (lf 12819005460) (lf 1548349) (lf 1548349)) (node (lf 2007269) (lf 134151828045866) (lf 2007269) (lf 2007269)) (lf 3162371))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 11611218053) (lf 9150449835259330035736) (lf 11611218053) (lf 11611218053)) (node (lf 15637979273) (lf 1004418179181199434) (lf 15637979273) (lf 15637979273)) (node (lf 13577380161132323242088) (lf 8560181064089500958776) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293049483) (lf 3449251) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906218155) (lf 100067101294636) (lf 15906218155) (lf 15906218155)) (node (lf 7852499013) (lf 9002983960264349253640) (lf 7852499013) (lf 7852499013)) (lf 113643749955258445950812216)) (node (node (lf 14429659287) (lf 107213927350316) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023607) (lf 14630649946) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 9002857866071852417044) (lf 8389369885) (lf 8389369885)) (lf 139104664527037)) (node (node (lf 33537050976269) (lf 138551552344160) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399599773) (lf 1004423674323501094) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781927) (lf 134152364916786) (lf 16577781927) (lf 16577781927)) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3490127) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 94568469331996) (lf 100616656707719) (lf 100616656707719)) (node (lf 1941707) (lf 1099005865245966440) (lf 1941707) (lf 1941707)) (node (lf 16443662547) (lf 8707746011679214305340) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667109314694) (lf 3539327) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384938639) (lf 963864884700430380) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 118756651761676) (lf 119311441748167) (lf 119311441748167)) (lf 141303956185305)) (node (node (lf 84626873552489231146975240) (lf 13087801408) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 9298276011418640646208) (lf 136901614297257) (lf 136901614297257)) (node (lf 106390194929471084095537184) (lf 8117540251321749930004) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 115457138689183988937637950)) (node (node (lf 121508719763613) (lf 1134999473395925008) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581247) (lf 14966882372) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 120958896275516) (lf 16712016101) (lf 16712016101)) (lf 3375389))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766217) (lf 9150449837458353291292) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 9002677715489687502856) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863588) (lf 9002956971651933814852) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 878294296514854936) (lf 12013723795) (lf 12013723795)) (node (lf 133603213598867) (lf 12214452278) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769369) (lf 9003056020057410568204) (lf 66526963769369) (lf 66526963769369)) (lf 8255332411)) (node (node (lf 119309428007061) (lf 16644595832) (lf 119309428007061) (lf 119309428007061)) (node (lf 67624059232299) (lf 1004418174752014344) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925315) (lf 7748515307749944885286) (lf 1925315) (lf 1925315)) (lf 9445859000902036996286)) (node (node (lf 1319067) (lf 6443089936) (lf 1319067) (lf 1319067)) (node (lf 1153027620231119008) (lf 15839518828) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 134153707094086) (lf 16040943787) (lf 16040943787)) (lf 3424553)))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 4362346521) (lf 117657945423896) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 1004413780731969604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211051) (lf 7969822200036403380274) (lf 7584211051) (lf 7584211051))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837765199746654346) (lf 864783493874843688) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6241804357) (lf 7231970428395444469768) (lf 6241804357) (lf 6241804357)) (lf 16577781975)) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 138551351017536) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 134150351650836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672121417788)) (node (node (lf 12550643867) (lf 136352529055822) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 1004411578487455764) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 8560262121186212380714) (lf 7986815079) (lf 7986815079)) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 15302230184) (lf 963853889584152600) (lf 15302230184) (lf 15302230184)) (node (lf 1044953874094915720) (lf 1004421478253002834) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1657395039200706664) (lf 8560199078488010473528) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 15906349229) (lf 117659287601196) (lf 15906349229) (lf 15906349229)) (node (lf 12544308438262711205956) (lf 81373255860236) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 136905775554793)) (node (node (lf 14429642887) (lf 878301994572759086) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 16643981408) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 7969876226739257507860) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131196)) (node (node (lf 85835946946058649289785356) (lf 702645106632753168) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472877) (lf 14966669354) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642343) (lf 111063023042616) (lf 66528037642343) (lf 66528037642343)) (lf 3440913))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 819750800968704134) (lf 102265050841116) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1810629) (lf 6789032397843495747592) (lf 1810629) (lf 1810629)) (node (lf 16846315731) (lf 8117513251714218213436) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784716) (lf 117660831105059) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1071961176664227982) (lf 102266258800686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 134149814779916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445854497302812360920)) (node (node (lf 84628054252200188107194376) (lf 14362894422) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136902151184537) (lf 1117010363385905238) (lf 136902151184537) (lf 136902151184537)) (node (lf 876645) (lf 101166210285606) (lf 876645) (lf 876645)) (lf 2105567)) (node (node (lf 6936696433977169445004) (lf 12482723856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 14966931530) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 108864805060676) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522845))) (node (node (node (lf 756688309476966532) (lf 3514795) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15637881001) (lf 981870487116922908) (lf 15637881001) (lf 15637881001)) (node (lf 6107619411) (lf 93467615510536) (lf 6107619411) (lf 6107619411)) (node (lf 138555110105316) (lf 9003002007648207601732) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14161436819) (lf 878301993096364056) (lf 14161436819) (lf 14161436819)) (node (lf 133053390676114) (lf 136351656640566) (lf 133053390676114) (lf 133053390676114)) (node (lf 16711884953) (lf 7748380189865518874644) (lf 16711884953) (lf 16711884953)) (lf 16980599003)) (node (node (lf 7969714099905612644488) (lf 878304194132918326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665770) (lf 1004393985764278284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315726437) (lf 9002956955159259398182) (lf 7315726437) (lf 7315726437)) (lf 8658067553)) (node (node (lf 1826977) (lf 85772107743256) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 1044940128856637490) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 134153975529546) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309867))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 155655) (lf 155655)) (node (lf 1237135) (lf 6715371531134182948888) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 1004421476508172344) (lf 1728707) (lf 1728707)) (node (lf 62129722662957) (lf 134154512400466) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2885902347) (lf 3309923) (lf 2885902347) (lf 2885902347)) (node (lf 58827831894059) (lf 100066832859176) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 107761266884616) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 9002956974950468698186) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 107212585041944) (lf 1946361877) (lf 1946361877)) (node (lf 65424767508531) (lf 119859250413626) (lf 65424767508531) (lf 65424767508531)) (node (lf 50033349713947) (lf 97866467393556) (lf 50033349713947) (lf 50033349713947)) (lf 16846250171)) (node (node (lf 1269787) (lf 107214598438966) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1004418175020449804) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 107763548586026) (lf 7852564549) (lf 7852564549)) (lf 8657969249))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 138548666662936) (lf 10805813401) (lf 10805813401)) (node (lf 1630345) (lf 1062972120760156228) (lf 1630345) (lf 1630345)) (node (lf 7449927727) (lf 8707709980683172020280) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559941) (lf 3457393) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 1134999473396236328) (lf 1417261) (lf 1417261)) (node (lf 7852417045) (lf 9002902895471056437256) (lf 7852417045) (lf 7852417045)) (lf 66528306077785)) (node (node (lf 3691175955) (lf 107213658783784) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 16912449614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 7231952420594004721684) (lf 53332555816989) (lf 53332555816989)) (lf 139105067180221)) (node (node (lf 14698111115) (lf 117660831318102) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 1099000914557960212) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 107764085456946) (lf 16040927463) (lf 16040927463)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 9298275989428408090648) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 1004423677678944344) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896979) (lf 8707836081472738623544) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973575) (lf 3506557) (lf 1140973575) (lf 1140973575)) (node (lf 11142328850567594852390) (lf 138550008840236) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 93467883945996) (lf 1761367) (lf 1761367)) (lf 136905775325369)) (node (node (lf 31337759301641) (lf 107214061436974) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511308769138242404392) (lf 864791191529979958) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778331) (lf 8117459186528457113620) (lf 778331) (lf 778331)) (lf 1056891)) (node (node (lf 86322065875085) (lf 10469212176) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 1062972119015325738) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282160193960349040680) (lf 129754720993336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277077))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 10469769244) (lf 1384489) (lf 1384489)) (node (lf 1941645) (lf 81372987424776) (lf 1941645) (lf 1941645)) (node (lf 8121131123) (lf 9003002003250161090620) (lf 8121131123) (lf 8121131123))) (node (node (lf 5570207763) (lf 286736) (lf 5570207763) (lf 5570207763)) (node (lf 63225878437907) (lf 11677859886) (lf 63225878437907) (lf 63225878437907)) (node (lf 5973401625) (lf 8117450174931155845132) (lf 5973401625) (lf 5973401625)) (lf 9445854496202495295672)) (node (node (lf 119307280507017) (lf 786499) (lf 119307280507017) (lf 119307280507017)) (node (lf 1116994424628641944) (lf 136347495825504) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925349) (lf 118758396592166) (lf 1925349) (lf 1925349)) (lf 2056383)) (node (node (lf 8117414157133615890572) (lf 786448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 14967046232) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742763) (lf 127556503011396) (lf 7315742763) (lf 7315742763)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 1138821) (lf 1138821)) (node (lf 8191210140627507527822) (lf 774702704026288152) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613957) (lf 1004410481660166204) (lf 1613957) (lf 1613957)) (node (lf 16980484331) (lf 134154915053656) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3228009) (lf 10403029131) (lf 10403029131)) (node (lf 96218878664843) (lf 117659019165736) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089988771729391762) (lf 127552476479496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 8560280157574954451026) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 10469269532) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 138550948364346) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 108861583835156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732019261)) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 1099000914021089292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 120957688315946) (lf 16443613413) (lf 16443613413)) (lf 17249050817))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 7896071238244798824472) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 1004423676470984774) (lf 1613961) (lf 1613961)) (node (lf 131407344877742) (lf 8117450199120411656248) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887652997286160605194) (lf 3277173) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 1134999473396383784) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852466245) (lf 8707809033486695284744) (lf 7852466245) (lf 7852466245)) (lf 66527500640313)) (node (node (lf 10268893331) (lf 11543273516) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 7231970434992514236436) (lf 8389402717) (lf 8389402717)) (lf 141304224653501)) (node (node (lf 15944730714125) (lf 1135026965952036954) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 1004411579695415334) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911047) (lf 120958225186866) (lf 16040911047) (lf 16040911047)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 100617059377319) (lf 756690504540028956) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 1062972122370768988) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 8707908139066776682552) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 3408255) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 864785692898099244) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 107761535320076) (lf 47834326425623) (lf 47834326425623)) (lf 136905641238745)) (node (node (lf 48929945329673) (lf 13087752250) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 1116998268757999680) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 8560235087493820203028) (lf 1827031) (lf 1827031)) (lf 1007727)) (node (node (lf 88521223348365) (lf 864783491727163408) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 12819333180) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 111063291478076) (lf 16712016103) (lf 16712016103)) (lf 3424537))) (node (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 7084369465202851627036) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611341) (lf 7969660047360073564168) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028083) (lf 7969939303522319876164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 117660831105040) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 95663954706478) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967257) (lf 9002956940865608237068) (lf 8120967257) (lf 8120967257)) (lf 8389615707)) (node (node (lf 119307817394325) (lf 1597552) (lf 119307817394325) (lf 119307817394325)) (node (lf 33539064487979) (lf 12818907144) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 7231970444888118886438) (lf 1990887) (lf 1990887)) (lf 1958111)) (node (node (lf 221199) (lf 105558351282192) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 15571083368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 118760544075846) (lf 16846266603) (lf 16846266603)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 4362346525) (lf 102264782405656) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 1062972120223285308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484269) (lf 129757942218856) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3178861) (lf 11476885643) (lf 11476885643)) (node (lf 129204227498123) (lf 136350717116456) (lf 129204227498123) (lf 129204227498123)) (node (lf 5973368901) (lf 7969795155348894924808) (lf 5973368901) (lf 5973368901)) (node (lf 16712130743) (lf 8707908156658962727000) (lf 16712130743) (lf 16712130743))) (node (node (lf 83572884127876) (lf 981891931620196380) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407757334) (lf 12885688384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 120956211920916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68726792364093)) (node (node (lf 6107389979) (lf 119859854393422) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026797) (lf 14966489108) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876165) (lf 7969822195638356869162) (lf 1876165) (lf 1876165)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 15369347241) (lf 9298023787849274884120) (lf 15369347241) (lf 15369347241)) (node (lf 1908953) (lf 1004421477716131914) (lf 1908953) (lf 1908953)) (node (lf 1657386792662171752) (lf 7748542339243313807416) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537246859) (lf 3473785) (lf 10537246859) (lf 10537246859)) (node (lf 103915460059277) (lf 102266124582956) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241689621) (lf 8707854069482969071624) (lf 6241689621) (lf 6241689621)) (lf 113643491687329514818043960)) (node (node (lf 12282159251) (lf 11677319203) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 136354072559706) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492374438441861148) (lf 7305793440084505690132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664395965)) (node (node (lf 51129237020685) (lf 136352529055856) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 1062972118746890278) (lf 139100906021037) (lf 139100906021037)) (node (lf 15503777959) (lf 103366441533496) (lf 15503777959) (lf 15503777959)) (lf 3293453))) (node (node (node (lf 13355901063) (lf 3539279) (lf 13355901063) (lf 13355901063)) (node (lf 127005875314855) (lf 95667980976156) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663117) (lf 1099008066416705644) (lf 1663117) (lf 1663117)) (node (lf 16443662515) (lf 9002893916859104002108) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 107212852977692) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780147877691534) (lf 9150548925446248644652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571270) (lf 120955675049996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303956185273)) (node (node (lf 84628054144109948558278664) (lf 1597518) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136901614297241) (lf 136347495694414) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 9002983966861419020308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105595)) (node (node (lf 103914386137229) (lf 11543085072) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 13289119814) (lf 1564859) (lf 1564859)) (node (lf 136904835899561) (lf 127555966140476) (lf 136904835899561) (lf 136904835899561)) (lf 3391773))) (node (node (node (lf 10268778629) (lf 3440993) (lf 10268778629) (lf 10268778629)) (node (lf 15637749927) (lf 963856088607408156) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879339945998) (lf 91268592222216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138555110105330) (lf 8117540277710028996676) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161207443) (lf 10200834072) (lf 14161207443) (lf 14161207443)) (node (lf 102266796662930) (lf 117659958689846) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711885015) (lf 91269397528596) (lf 16711885015) (lf 16711885015)) (lf 8255135803)) (node (node (lf 119309428072601) (lf 16912449571) (lf 119309428072601) (lf 119309428072601)) (node (lf 32439015923739) (lf 1004421473286946824) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 7969876236634862157862) (lf 1990851) (lf 1990851)) (lf 2105473)) (node (node (lf 1319063) (lf 117654187327504) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 16376127604) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 118760812511306) (lf 16846250187) (lf 16846250187)) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 6509830169) (lf 119856968712216) (lf 6509830169) (lf 6509830169)) (node (lf 1630405) (lf 1004418178778546244) (lf 1630405) (lf 1630405)) (node (lf 7584211047) (lf 7748515314347014651954) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 1053944579064430763) (lf 9150449844055423057960) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7852499027) (lf 8707709954294892953608) (lf 7852499027) (lf 7852499027)) (lf 16577781943)) (node (node (lf 1677910035) (lf 11274616867) (lf 1677910035) (lf 1677910035)) (node (lf 101717107859607) (lf 14630469710) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 7231925398996240449556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792886373586534460)) (node (node (lf 14698127515) (lf 138546787237955) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860077) (lf 1004418175557320724) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 9002983978956046925866) (lf 7047274567) (lf 7047274567)) (lf 3293443))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 125355869667460) (lf 9150548914451132366872) (lf 125355869667460) (lf 125355869667460)) (node (lf 1663051) (lf 1004423677276291154) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 7969939296925250109496) (lf 1990771) (lf 1990771))) (node (node (lf 11611119757) (lf 3219847) (lf 11611119757) (lf 11611119757)) (node (lf 15906218125) (lf 119858310889516) (lf 15906218125) (lf 15906218125)) (node (lf 12544200349672228290580) (lf 7231790286609372577804) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 136905775554777)) (node (node (lf 14429905047) (lf 878304193596047406) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 16912449632) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 8117450179329202356244) (lf 16980353181) (lf 16980353181)) (lf 9445872513900345000124)) (node (node (lf 85837127537679366701088780) (lf 10200743952) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 1004410480452206634) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129454243881) (lf 115461069619256) (lf 62129454243881) (lf 62129454243881)) (lf 3457297))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981531660455) (lf 105563585773596) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1941701) (lf 7231754255613330292744) (lf 1941701) (lf 1941701)) (node (lf 16846315699) (lf 8117540273311982485564) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784712) (lf 107212584452112) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 7969822179145682452492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445854497302812360888)) (node (node (lf 84122774184073) (lf 14630469667) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614182553) (lf 1135024762163822678) (lf 136901614182553) (lf 136901614182553)) (node (lf 876647) (lf 103365233573926) (lf 876647) (lf 876647)) (lf 2105535)) (node (node (lf 8117288054694580748428) (lf 12885426192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 14094426194) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 111063828348996) (lf 1925227) (lf 1925227)) (lf 3359007))) (node (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 15637749897) (lf 9298140883638609985564) (lf 15637749897) (lf 15637749897)) (node (lf 5839151123) (lf 8707628889501600137224) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 8707908145663846449220) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376620322962) (lf 138550679928886) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136354006220952) (lf 7969741118750436147220) (lf 136354006220952) (lf 136354006220952)) (lf 16980598971)) (node (node (lf 7969822190145161576596) (lf 107214598160438) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665754) (lf 12818939916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 8707836071577133973542) (lf 7852597349) (lf 7852597349)) (lf 8658067521)) (node (node (lf 1269911) (lf 6862891440528599253016) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 1062972119552196658) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 118761349382226) (lf 1941613) (lf 1941613)) (lf 3326251))))) (node (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 1564823) (lf 756688306724732952) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 1044940129259290680) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 120960775323736) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033385995) (lf 3342691) (lf 5033385995) (lf 5033385995)) (node (lf 90068884478223274941366282) (lf 102265856147496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361344659) (lf 115457848393736) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896983) (lf 8117540285406610391122) (lf 7986896983) (lf 7986896983))) (node (node (lf 1946329093) (lf 107212585173016) (lf 1946329093) (lf 1946329093)) (node (lf 31339772698647) (lf 12483035194) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072629275) (lf 101165002326036) (lf 67626072629275) (lf 67626072629275)) (lf 16846119099)) (node (node (lf 1946378259) (lf 1135014320695902262) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 1004421473555382284) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906709733) (lf 108863060230186) (lf 15906709733) (lf 15906709733)) (lf 8657969217))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 12953329821) (lf 9150404799263056248856) (lf 12953329821) (lf 12953329821)) (node (lf 14564253833) (lf 1099000917779185732) (lf 14564253833) (lf 14564253833)) (node (lf 7449731119) (lf 9002857885863061717048) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740152582149) (lf 3482023) (lf 24740152582149) (lf 24740152582149)) (node (lf 33538124898317) (lf 963862685677174824) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241853509) (lf 8707773004689676255240) (lf 6241853509) (lf 6241853509)) (lf 66528306077753)) (node (node (lf 3691175943) (lf 107213658914856) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925142) (lf 119861129461846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 7748461254658811691028) (lf 8389369947) (lf 8389369947)) (lf 141304224719085)) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 12819152934) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 108863597101106) (lf 16577798375) (lf 16577798375)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 92369446043676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772377291) (lf 1062972122102333528) (lf 15772377291) (lf 15772377291)) (node (lf 7986896947) (lf 9002983986652628320312) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 3539325) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 6863008545114027376684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 97865930522636) (lf 48934106587207) (lf 48934106587207)) (lf 141303956283625)) (node (node (lf 18143619751945) (lf 107214061568046) (lf 18143619751945) (lf 18143619751945)) (node (lf 11511308765289750265880) (lf 963875879816708160) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778327) (lf 8707773011286746021908) (lf 778327) (lf 778327)) (lf 1056887)) (node (node (lf 103914386186389) (lf 864776894657298448) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135011022429847708) (lf 12819251250) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13282196222757368004648) (lf 134152767569976) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326229))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 10469900316) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611397) (lf 6936642379230459625480) (lf 15906611397) (lf 15906611397)) (node (lf 8389599349) (lf 8707908141265799938108) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422773267) (lf 1597456) (lf 3422773267) (lf 3422773267)) (node (lf 11289668611578869858322) (lf 136351119769646) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769431) (lf 9002893890470824935436) (lf 66526963769431) (lf 66526963769431)) (lf 2056315)) (node (node (lf 119309428007063) (lf 1597536) (lf 119309428007063) (lf 119309428007063)) (node (lf 9150449853405433495704) (lf 1135043453861691488) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1990885) (lf 127554489745446) (lf 1990885) (lf 1990885)) (lf 2023663)) (node (node (lf 270359) (lf 917520) (lf 270359) (lf 270359)) (node (lf 141300197728441) (lf 14765514844) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255266891) (lf 129755526299716) (lf 8255266891) (lf 8255266891)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 774702705234247704) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1004418178241675324) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 127558113624156) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 3260777) (lf 11476770955) (lf 11476770955)) (node (lf 129204361732267) (lf 119858042454056) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089990970752647314) (lf 129751499767816) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 9003002015344788996178) (lf 16712130803) (lf 16712130803))) (node (node (lf 702645114753925252) (lf 10469531676) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424633258023) (lf 12885540928) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 111060607123476) (lf 121510733439179) (lf 121510733439179)) (lf 68727329366109)) (node (node (lf 3959644179) (lf 107214866743354) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 1004393986301149204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1941733) (lf 127554758180906) (lf 1941733) (lf 1941733)) (lf 17249018049))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 864774697781821464) (lf 352291) (lf 352291)) (node (lf 15638143173) (lf 1062972120894373958) (lf 15638143173) (lf 15638143173)) (node (lf 62129856946281) (lf 9002893914660080746552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12684992683) (lf 1116985074618597416) (lf 12684992683) (lf 12684992683)) (node (lf 5973254165) (lf 9002956938666584981512) (lf 5973254165) (lf 5973254165)) (lf 113643749955258445950943320)) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558569) (lf 138552827412566) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 7969840197942238478356) (lf 6510321693) (lf 6510321693)) (lf 141304224522429)) (node (node (lf 33537051025421) (lf 13087146080) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 1004418176765280294) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911015) (lf 127555295051826) (lf 16040911015) (lf 16040911015)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 756690505747988508) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663173) (lf 1099000919389798492) (lf 1663173) (lf 1663173)) (node (lf 16577896691) (lf 7969876248729490063420) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 981879282807193644) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151174) (lf 108861046964236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905641238713)) (node (node (lf 48932092846101) (lf 12885426211) (lf 48932092846101) (lf 48932092846101)) (node (lf 136902151184567) (lf 1135012667535917120) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695256) (lf 8707809040083765051412) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 974959)) (node (node (lf 103914654638229) (lf 92365419511824) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 14966816828) (lf 516151) (lf 516151)) (node (lf 136904835915945) (lf 115461338054716) (lf 136904835915945) (lf 136904835915945)) (lf 3490073))) (node (node (node (lf 10268778631) (lf 3318163) (lf 10268778631) (lf 10268778631)) (node (lf 1333096278779019272) (lf 7896026204447548293148) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1062970471896088716) (lf 8117233999950018412552) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104933028069) (lf 8117513256112264724548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 13087014928) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 102266795671606) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288921) (lf 9002983962463372509196) (lf 6510288921) (lf 6510288921)) (lf 8389615675)) (node (node (lf 101715094446217) (lf 16643981347) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624059232307) (lf 1004403881100640264) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892547) (lf 7969840207837843128358) (lf 1892547) (lf 1892547)) (lf 1958079)) (node (node (lf 188431) (lf 105559559241744) (lf 188431) (lf 188431)) (node (lf 9445602264933595545760) (lf 15838576703) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726059) (lf 120959567364166) (lf 15906726059) (lf 15906726059)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 6509830173) (lf 105563317338136) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 1099000917242314812) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 134155988795496) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624369291) (lf 3195245) (lf 13624369291) (lf 13624369291)) (node (lf 102816082649227) (lf 138549740404776) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852466259) (lf 8117369107938839773192) (lf 7852466259) (lf 7852466259)) (node (lf 16577880279) (lf 9003074076237361938520) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 107212853477404) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 12885819456) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 127553281785876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658419804)) (node (node (lf 10537361555) (lf 13087014990) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 1004403881905946644) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 8560118005998136262698) (lf 1892455) (lf 1892455)) (lf 3195139))) (node (node (node (lf 1155205) (lf 3227973) (lf 1155205) (lf 1155205)) (node (lf 15369314437) (lf 83569326800920) (lf 15369314437) (lf 15369314437)) (node (lf 1777801) (lf 1004423676739420234) (lf 1777801) (lf 1777801)) (node (lf 1657395039200723052) (lf 7969903268128231079992) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852498965) (lf 9003001974662858768392) (lf 7852498965) (lf 7852498965)) (lf 113643749955258445145505848)) (node (node (lf 14429642899) (lf 11677491246) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 138553095848026) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 7453367392674450538516) (lf 16980353243) (lf 16980353243)) (lf 139104127525053)) (node (node (lf 51131384569877) (lf 138551552344176) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 1099000915765919782) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 107764488110136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 8043564128240474112028) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722117) (lf 6124949611188743929864) (lf 14832722117) (lf 14832722117)) (node (lf 16577880275) (lf 8707755018878469062716) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 1597475) (lf 18143082815497) (lf 18143082815497)) (node (lf 1071961176664260774) (lf 1116987273641721900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191327264458147414166) (lf 127552744914956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956054201)) (node (node (lf 84628054252200188107210772) (lf 14362001443) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115288604825) (lf 981902372954128470) (lf 106115288604825) (lf 106115288604825)) (node (lf 12987084341976450662432) (lf 8560280123490093989908) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2105591)) (node (node (lf 121506572181645) (lf 11677319184) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 14966898758) (lf 1564855) (lf 1564855)) (node (lf 15638241449) (lf 129754989428796) (lf 15638241449) (lf 15638241449)) (lf 3473693))) (node (node (node (lf 11342520453) (lf 3473761) (lf 11342520453) (lf 11342520453)) (node (lf 128104447402121) (lf 963856089681149980) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879339913230) (lf 6936723444023752441864) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136355885498596) (lf 9002983993249698086980) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013756563) (lf 10201096216) (lf 12013756563) (lf 12013756563)) (node (lf 133053390700723) (lf 12214599734) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564384921) (lf 6936723450620822208532) (lf 14564384921) (lf 14564384921)) (lf 16980599027)) (node (node (lf 119309428007049) (lf 16912449603) (lf 119309428007049) (lf 119309428007049)) (node (lf 67623924949035) (lf 1004423672310235144) (lf 67623924949035) (lf 67623924949035)) (node (lf 1089999768121016514) (lf 8707745999584586399782) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 8658067577)) (node (node (lf 1319055) (lf 1117010363385823248) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 16376389748) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 120959835799626) (lf 16846250155) (lf 16846250155)) (lf 3195179)))) (node (node (node (node (lf 873778601320824964) (lf 3506491) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346513) (lf 10201333784) (lf 4362346513) (lf 4362346513)) (node (lf 14564253893) (lf 1004421477313478724) (lf 14564253893) (lf 14564253893)) (node (lf 7584211023) (lf 9002956961756329164850) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559947) (lf 3285391) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053937981860438154) (lf 9298023796645367906344) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6241804309) (lf 7748515291257270468616) (lf 6241804309) (lf 6241804309)) (lf 16577650871)) (node (node (lf 1677910023) (lf 11274838056) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669479) (lf 786510) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 7453286327881157722132) (lf 1810525) (lf 1810525)) (lf 139105067245805)) (node (node (lf 12550627475) (lf 138551552344142) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1004421474092253204) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 9003001993354556440618) (lf 7047274535) (lf 7047274535)) (lf 3318163))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 15302197380) (lf 83570400690200) (lf 15302197380) (lf 15302197380)) (node (lf 58829979639883) (lf 1062972121699680338) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255348851) (lf 8117513249515194957880) (lf 8255348851) (lf 8255348851))) (node (node (lf 774704907278172292) (lf 3375485) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 11543511084) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308438262711205908) (lf 7748299120674179547148) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 136905775554745)) (node (node (lf 1253401) (lf 107214061289518) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 16643981424) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 8560172037099036901396) (lf 138553297944732) (lf 138553297944732)) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736280084) (lf 864774695634010128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 1004418177033715754) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642341) (lf 118759604551736) (lf 66528037642341) (lf 66528037642341)) (lf 3490065))) (node (node (node (lf 22541129293831) (lf 3408215) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035923583082487942) (lf 10469621788) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1613965) (lf 8707493781512778776584) (lf 1613965) (lf 1613965)) (node (lf 16309182643) (lf 8707836083671761879100) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971768328) (lf 107212852920336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 32439284424723) (lf 117659421818926) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 8560117989505461846028) (lf 1777753) (lf 1777753)) (lf 9445854497302812229816)) (node (node (lf 101715094462613) (lf 14630469699) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 9298276023513268551766) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 942183) (lf 107763280150566) (lf 942183) (lf 942183)) (lf 2056439)) (node (node (lf 8117414157133615939732) (lf 638992) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 14966997074) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449976939) (lf 115461874925636) (lf 7449976939) (lf 7449976939)) (lf 3440927))) (node (node (node (lf 1812045835) (lf 3162467) (lf 1812045835) (lf 1812045835)) (node (lf 1044936279962468488) (lf 1134992876326617116) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7718264915) (lf 97865662087176) (lf 7718264915) (lf 7718264915)) (node (lf 8121147507) (lf 9003056050843736145988) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 107212584894488) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 105565599039546) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 9002758786880050085908) (lf 1794139) (lf 1794139)) (lf 16846315739)) (node (node (lf 7969822186296669536392) (lf 963877534855512118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558541550600218) (lf 14966423564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 9002983976757023670310) (lf 7047258181) (lf 7047258181)) (lf 8658034801)) (node (node (lf 1269903) (lf 7084252369413516525592) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 1004410481391730744) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 120960372670546) (lf 68727060930667) (lf 68727060930667)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p32987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b467c4cfb9fee33ec25c8d729fef12942508cf89feb0e847f9c52f1f8135be6b784ad1ad93f2e0998fca9fe300cc7d7856304793fbe10a83971fdb062c0df4feb894a39ba0f3c7810a8e3f8c23d886510ce232c461887110be1fe40f384d09fd31e04276852f1fb63f9e10b887d0fb606fa7f2c78109da3f6c10b887d1fca1f6e41887da9fcb06fc15681bc9f83088c7e04fe3832a1bd423d850a9fc31bf41c54f279e4e06f22abc5430aad2a9e27684e3154d28ee27884ed09c628ea7efc3d702620c8a7eec875116322cc4584fdb8a86085c29785529fb316ac2ed4fd7809a00c403d4fd59a8639dc24c8e729fa7356473d84a31d1d3f463ab875f0e71123632f848c9f9f06641064fcd833202cc0ed4fcb8a9a1a6c20b84da9f93153475d8faf0d36136a7e3ccff1af6128c6bc4fc5974a310c2518c269f8737a468d84a31c09123607d848c9f83150c3c485531e360f827dfc037057a08f21c6c3d5071931de0f981fd02f1318e019804d00f51ff62f280810ac20a1c44388250ff9315e63b8c630366315a7dec1fb041205e27ddcfa7044a07f40ef4fb981e2123a7dbc011002e01ea7dac01500f53ece2a684fc9f631d642f5873e9f5f01341304fad8a9615342444fab8b6616bc3b94fa985160e2a174c23105d13e9e11281789f4b1014078848c9f471bf41c64fa18bca08bc1548f0a9f3f1e341f74f9d880a12327cdc59d008a171c7ccc0691f2f22443d6c86f0f59211e2d5825c8fff211c3ff4f95818e0b222d0c5a10c8e0c3c2b0824b0f46221a1c7c3d5071d3e4e1ea86fd071d3e460cd81e09f1f17e404c82a085b70f6416d4f8d87a6089c1f54f8b8b2609027c4ccc519960aa466c4f878afe171a7c2c2d71f0718ac314857695ab08bc040828894f3106c21d49f794f22b5405489f69f0309c419382629eff1fd43d84f7d9a0e32040a68dbe9ef73dec7be8af1067e2bea7bec33106722c627bdca2314260ccc50b4f798072043a7bbc75f0eaa1b8a7bac7790e313dce6af826b1bc93dc609984d89edf0f54328865507213db60f981fd02f53dae1ea86510caa0e2a7b4c22f01120a227b3c2b91eb920ee437883a9ecb07cc0fe81809ec7165401e823e9ec3164c3394f5f806e08e27aec037048132de39a86748f8f20943e34cab995632dc2508ca09d7716d475d47f989da154a3f5c78d0e7d1ef611087850a8618841e880c706d621c443b88cb114e1f743ff88c90f7a22947ad82c901b6037431b86390502167c0218081004617942bd82890ff61fe443788af0f3a220c3f580090ac2092c092868903e21d4c0c286e7071d3d6e31083d1018e0b1a7acc3bd0f1a3b027abc6210c0e18da7aac77d07bd3d4e2a187850aa93d461fb858308113d3e66682b91b913b7e2c08ede9e9b3cbc3c587729e9710042a6841a9e9302241434809917620227a3cd0b029a37820c1c039047d05fe0bf81f50305124607d849086270f3c1894f45804e102403287a78f4e20d27a1c58b04793c5e1e58f169e83009c2044f3f8802014420d4f3d803e3b1417883269e77209c79cc8cb0ffd3cde2a18555037a3cd64398f3391861f52798c13303013cbe37c86f70aed3cb62f8862c9e570f4c3c7834f07e53ca61e983f29e4f07b406d4f258df614ec39f4f238c4218e2790c621048a0b2278fc53b077e1d0278ec54304463c5c2aa8f1b905a21e643d88789e330eec39d4f1784460f8a78ac0351dce007a789c54b07aa1c1c3b94f118cbe03ec17c41e58c9e15dc348867683c7078c0f981e49e171584785860a9e1f168c02384148f4f22f43d34f0d827e01a2372c05708751b8637287570dc13c2e44a88bb10fd3c262f186089e0f08940be4f05817e07140e6820c9e070e1c1064f018812182c41b8899915e226277fc69f027a0c9a77ec16902ba083277dc65d0e0e0bea77cc69f027a136277bc21703e2154c3ee88cb10e11f1644f87c49deb1aec36387729de71f3c43d88b69de307dc0fa82db0ece0ca2777c6fb0a3104662c5823a8227046400781128da7023c05f46c18d821b4c3b94eed9dda05ac0874eed9dce08340af810e9dd7178c3054ee98aee18b432887729dcf03b4075820c9dc309c411c47ef8b8e1f9e77087e68e870f6416c47418e821d543a147a38f461fba772c7ed108b21bc4224ee38ea618e446488479196228241fc8bb108d1e563ca883e9dc322ec44447f591761fd276fc7110c15222e2ce84128f331e6444548418f32210276ec79f0ff53b6e42388bb11291fa645e87e89097332c15d8cd885ab0f6416a479f8f3e212a76cc77f0d653b5e45d87e69dab1f9c45d88149da7202c768c8af0ff13b3e2cf85c69d9b03c408b4ecb81be3b2643b8ec7914e1ef209dc1370276007a762c139026a007a761c12f025a007a760c3d307e13afe37d819d0a313af606380dc9d77015c1304eb9875e089c1f843e187960f8233dc0ef05f119d633d85670ce928f627784ed09c228f275bceb70926129c7144eb79c56126c71e4eb581de3ace32a82f89d6307d40fe81e09d5f0894756c13103013aae0fb81ff03c13aa6259849b1c813a9e2b682ef04c53a963ae875505220e3a751c75d0eaa066c1c64b618eba1d6c5acc04f00a608325abcb5909da138c5ab4b5996c213845ac4ea1806a045a74fc495094e352a74ec2ad0552331274dc22307bd) (ReplayFast.packedGroup 6 0x22142b041f18fc607c23f0c7e103e11f7e3f281f08fbb1f7c0f847a18fba07c2004c7a100111e763ce80088f371e6c00447978f2e00223c9c79300110e061e6838086f30f341bc437d879a0df21bfc3cd06fd142e2a2850a899f151c26744d18a8e134223bc54908ed11161fd84448aa7150c2a9454f8a86153a2a8c5430aa13a7e2578e9e9ed3088c7fc4f5987aa3f82777c54b1ddd318e1398c629e2f0f4c7cf4f0f8ec23ec277fc54d1ee13be61ea8fa29ddb10147dc4ee184423d4a75fc7891e2d3ae62f48f688923197c2484e2787f23c3a6bcc53b1d7d35ce01c8ee085af0f6416b45158a961452226c40308990c961eb832486530f5c194432b87ae0caa244c40509110e461ea839087170f541c5438987aa0e22245c405091513762a684dc89b7153426d44d98a9a1362191c3d706450c9e1eb83269adf0f5475c441b8802106a247c405091d13562a684d489af153426b43ed87a60fb21f7c3d307dd0fae1e983ea8a3b152c28e45198a96146228bc54b0a2d146e2a5851a9adb10048004cff86aa3fea67ec4f71f9533e62c78fbe98db10147d64c578b26060a407c2271eb11fce2a68ef88fe30f5c77f47d582ae1f3643a83f191661f321eec031022a00c47da42d984b609842d782d884df0fc413783dd14462a544f480631ab6318c64043dd94462a545a1836907ba1f2e3e58ac3047208ec019858f0fe51f2e26f8393075a0ee45858a69031608440828533037e1f5446187cb2016056a1eec3dd0fe11fce59f89e90c0e018c64747f194463d8c54a86750fe608e401987f113d2018c64884b919091fce1b48a231ec60ee453481050fe633fc67c8cfc8fe7288c7b18a9518c61fc64f4806318da31a42568c7287bb00e411c83dd16860fcc01c80ff14460e4c58c83cb0efa086c1ef882911661f343f884df02ae046c0918121165a2bec34f83d7022a03bc19347f196320e4c1e58b430efa288c10d83df105222cc3e683f3007208fc2c580ff1ec636fc3f88afb0242054c02d843b1d76356a3f8c03907ae288c08a84e501de3bfc59643f3807208e41b483dd8772044a137c67507e20e4c5a18d6f07ba0f4c11483f307260f741a68afb079e09bc26f84f716762cb42a1877b0a5a1a340958315101e232c4388553044227a2137cf6304de35cc67f8d7f095e35e2137c39307ba0d3457d83cf0452315c59685470d1a04ac18a880f1026232c43d87d30fe21f8c3f983b914d214cc13747f39d763d8c08c8ff1087509be1a68afb079e0e4c54a83ad161627a40c58213038207c406a826e87bb2a5458c83cb0efa0f7441488b30fe609bc02d8e2702fe0d840988d6d02f608945344e2789be2cec2968fc09adf3d8c1f88039047e08e42b1858f0b160abc6b783d304520ee41f9815f02de05cc1a6843b1d7625cc08b8019002a03c40768f4b041a106c26c876705ae034a6b7c56307262a545a18b1907961df41ee882911661fcc1378e271b8a371c6db870f095a35ba713c05b12e605cc1b0843b1c4e35ac6af84ad1ac9389e1eb816b02e6057c372831f1e96388c08b9005038e0832711c0f11dce3dc479f4d718b12176c633c56d0ce50fc633a83f098af04cc7e4817a90c721ec4314811916620421f8cc571686319c1f88d711686315c63383f1163200e411f858f1ec63bb47118dc50e22371a711ce231c4e12b42598d6e9ddb2d0c62b8c6707e22c6401c823f0b16158c7b1897306c2057c0b7817302d60f5c21d86e51e963bb4534810b200a3f3c00f4eed874a37446e48d7d895a37621f8c039047e158c11c8a9507a6401c5118fd713d2018c1f683f106ca07cc0fb81fb044e0c5c7768a69002a097c6388b0b073e320a638c28b0711319e6338c711ae30da45118a9513d2318c0318c8098e32c646b881fd03ea04c4097836104c2158c11f80370066076c0bf8a69074a31c26b8ca951ada29a46b88d77817a3d7a6b8c2250efa0f2c0f181db0a3e066c585839907ba20a445987f304de016c0bd84df1adf3f0459d4d6d87961df459d85311e3931c626f8ff31675319e1e99007144631c463383ec98e32a5456182391ebe00cc63883a7073a29a458582271937066c0ed4c7193d2018c6414c67a00e0d9418b8a2307a63d8c54a89e918c60fc403181f3044e29a4633810518e5319e6388c9b0972319a638c39f0e222c2c1c482b3056231c40d98c5e99ef096c12e800b0ac608fa62bcb431ab63d8c62b80390306163c67b836902e635b46b587111aee12b46be4d6d9ade35c267bca9507a627a467b8a2300c60fc40f981f703f6089c776801500f631d267bc16b1d81315e7b18c571f8e2c6467b83a3074a0e645618a69161608940cd81db057a403a67bcd711ada12e467b4fc7a00e315a67dccfb1f8d315e5118369201229a454a89e900c6315c6ae900f9ad21c446b54c578b1e3efc11f803318ad40368048112a017018c4f45009844e3b02803c2291d8140160278fff04bd400e2d985ab0db91b9602686e485a71dcc169820ca003015c2da841a9fff0344067801e9ffb15bc00b825e9ff70f5c34a8131064d3fe62a187890aa53fde68a8dd303663352752c1a31d493fbe3c484ef0a5e04147ed8f351fdd34ee69d8497096212b469c4d75872e3fca69dcd75094a128469d4d759a9212e4736448d880a12326b9ccf91aea12e467e4cf98962)) (q (ReplayFast.packedGroup 6 0x220a82bc357020a288a810c61f20414156063905387c240ac06d42f38e02067c1798390a0a30a2c3a1504f87e2055a3edc7db118d41360ca86f506fd3f860e08fe101b5412e0fb820502f541260988328917f147c45f5047809a097a45fc6ef0ef614e459a819506fe207c40d8879104a22fc2a9850b092e1c62822c29f0721410e12f832aa0833f3c2aa43e78b56097a137c393167e0f9c58c8b3b044609bc3ba83e1105a21e44f485571056229442987bf1646137c30f80c908ee18e406e840f0b72016c7b1843a87cf0f9c59d826f0eaa1dd459f878d07722d0c5618607207140fe2c7823aa07327a459182210192187c31b88a910f2214c2aa84750a3e148c21e8b35205f067428d43e796760f9c1c98a6916320fa610b903887cf29a459d826f0f1a2d0c29883e707d2085c3ba8b3f152a0e4c2aa887310fa40bc799860715860eb458583cd031606fc07f854313d22c8c064901f0fbe016c031811b02f2288a817c393205d40f658c903b842a2cec81cc52f0f95409610b9024a06f14b43e55035834e40ce383851a90d704140df47d18ece136a31dc1550fa221aa31ac63b0e9218d2818c215204540be4398877115a229438d874d0c6d408e3c383e084df2c8c1c9902304de0ef458c853d1676088c3c483e1105a27a459f882b114a214c3df80c90c3e036c23a8637013a10f42fe8f6308dd40b606483e101ba40ae3df882ca0531e241f05023a04629a42978b3aa04f00cc11f502394d22cec137902313d140967708f350381408e10b83930f962c641dd83b115862c2c054818b03823ccc4398ee1167d1f2e3c487caa043032423a501f967e2c8c77080c91f8d40768088638a037229431c5019966a1bec28d4fbf9f7e036a80bc82f115540563c98832a02700cc7d850119ff2155a3e7c7cf1059403e0c686ed201711ec28550018c3e18e27fdc5551ff321e44544ff18c4e0b227f2cc89190a12b46484fe385723d7a3e0c0dd0f8218e27f0cec70fad3f5e376850a9fab08140c04fcf8e363f2e45688729f933b847e3cec901b909be5a1826f16322cec296839316861df411187ca9f7f032459147cb87c21f2c4164fb990761f8a7dac0391f63162c11f4fa38246055a137c26f16863e7c7d14fad833a2cd27d1cf63152a29a4794820f03ea07dc1148b3b13d2288c3bd853100c63e8c21b8c85191632dc6488113097231927d1ca95144627a403185431f4600cc631823f047201ec2b383ad055e005417d8b0b05aa0c8c1e6818b15ce2bec063855502423ea63d088709f4713bc6444f9f844e3ca2025c049009608327cac79d0fc53e162c385da9f0308a47944ecb9d963b827b8c1f111093d5e06d86370f831f044554b2d8b0e3f62137c26f16320cb45a18b3b0a5a1df4461431181920372137c26f06220ee45968e23806608e2596ca9507722b0c1d7823b023208e47af85650b1e00341508e228f9721e42aa431194d22d0c18884df0f9605cc27b834d165a2cec57d867502561a343bd82170a62154c43a886109a211e47b18fc3094a3d562508d0a8f970cb454a87cb1445388e1f2826b07e7316464782ab18f50f9666b8e150556363a188ca6904de090c5a18a9507e60d3457d83cf048a2b9c1f2805b00ea27a411c8213075a0abc58582d505ae2cfc0c586ef018218643bc8b230a9203743dc87a10622220a1f2c3e51ec625cc71182af04762b0c7af858f167e27a430380a919b1388e16a82d7041608143b3862b02f600e40c18fff0b16388c21d43f394d2288c1f98f630cea04146898f499a363d162568d0a9e83208443e4f3d81f6197c17d426f865a09ba79bc00b002a045a78ec7190b021c6a3dec3d50f79388e1ec8e2285a70f641694f05806a3c12780c40314f11ff611787fc9def3e0412f4ef187ae3cf275ec5431ded3a6e1fb8f0083cf1a0c0f34c718a5e3f922d0c22d0b41234e1ec8f8491a3085c79b48cf87ee3d12466cd3b1fa91fe63c087f891971de47ab48c387963c72460c3d518e122f62a28fe291770f447ca48b387b23ea2457c3cb1ea9229e1fb8f40911717a47a4487b83f23bc2437c3f911150b9e11882e687c70f2c1f142c787a20b1a144c22f05110a1e117828690d3087c75e45558a86155220ac3f908290c561e78314849708b41254249845a0922123c22d048d0b261e882c885870f44161444387f6110a1bdc3cd06f50b2e1e882ca858b0f4416242eb84620baa418c3cb1d350f7e1e583de88130fdc204441387f2104a284c5450a1114362a2850c88eb152423a47df90621f7a417c831105d20864188820900f20c440347d190621f423e0c8310f8107c643d81f08fb321ec3ec485390f6214a412c87b10d11efe43d87be8f9f21ec3e74009904a0022411c82510451ede41287b68f5f20943d7480d904a20323cec86f0f391ed643787b4914b229c4524851914e2142401c8a71005216e459885a90c322cc43048ad91862302433c8c310cd21664618858903b230c40e48839196220a3d0c8cb0f412196465886490bb232c42e484f9196213a40dc8cb1035227e44f88ac90db227c4364819913e2062424c8af10911ece45787b2902f22f440b487f917621fa3c9c8bb0f251d4e46787529193234c3a94887919a1d4a442c8d10ea5220e46487528ac3220c2b048819102158243fc87f0ac11f9644385608fc7) (ReplayFast.packedGroup 6 0x78c75582bf0e8200e41468c570b26415483483e3105a1efc7df48bf87022cec4f48ae71196189438480a7017a332c45f8b19044e3eb466a846119b219d43888cda870327a457388cb167e2cec31280a7013a0e045618a231686203c29e8b1903c63aac81c907b1616066c37e908108a6146c83a50838bfa42063a0907f80723e2a83dcac30f0a029c1b58395205220ac452907b1f1e41fc31b861f164541fe04e85fd0e8211bc2c9803b048141ee3a18d830c3241c61558636a0731f2c1568e110c2240de01c824094470e045618b3b13d22b9c5118b19074640da511c38115862cfc3038b3b0f0a189405382271d821d5481c4381813a2cec59f878513d22b9c4658625014e25cc1c08b19117e2d0c29e861503c63aac15f8741051a00e462b859320aa288c83483e3105a21e482cc4ef0aad41563a0810b0cee007c37b824f0e7e25be3ac82da917f029c45f8eab12de2c2c1cc9036a07720b44b8c8790aad25be0cd907a917f029c28f84610f960afc1cc828b16150e0604e8b3f0f0a27a457388cb0c4a029c4b8896f044e3e344078ec116861d6483e8fad16163b84377887110e621dc40d8865115a229445f81e103c63aac0c2819d0e860b6c59a82810a1614341c0864d010640ec31b87170c6a186c30f861d0afa110c3cfc79f0fc540ee6e9871104e2315c70948bf90ca206c5a186ef079a0a9404e87850a8606ac053897112de118429c845b057e2cd433a8281032a142c28688bf0702120423f808320761c5c2508de6a07717fc301871120b237a43d8901f805602ba573c2211675232e4658ae69e771c141c748cb967e27a4063862516761e144658b191e76036c80f90550f723ce47ad82a9158602f481d4f3b91962c643c28621013a40ec5618f3b0c6e22844558f39105e3d6c15390289e770ab415590291e763d6a81dc8cb16321e1406380a720763b842ab851f1d6214b45a190711eb60a0430a82bea0e3137c4028f390f7e209c06e8ebf00b60cb40a88a23044a0602465c785101e2d0c465809d203e181c05e8ac29197203c5a182270f0a029c7d68ee110ee40ec45288cb15853eb6053851f0a463eb40f0503b8c4221c443b8f39114a3d6c31b82810bfa0afa80fc0c70c423d5a7e7c3a50efa0f82304c39f0c112a5606380da94d314c4460c77b0aa9189659d8a690c4a2a544f48213014e2cfc3c288c11686407c8328b1920760e841cb8ac316163f3c37e8ae7018e18848318ee10a3e06e429280db166a1ee40d3851b109e41c459150658f1a401a80fc9e914d2189454a8a2300c6084c297901e91831e1454a8213014e14c482e8555163221c479c881b20ca374c1d3839f15862c2c8318ae7051641f476083ed03e607dc114836511820c5c16a507d85161d543ac838f03fe4142831c877114a3b1c4388f39018e188479188bb04d6037282ec3a520c5189659d89e90c4a2c641328afb16862cec4f48213014e25c44b78b3f20760e841cb8ac316163f3c57380c70f7a3b840dc852501b62cd43dc81a71e723e4c80cc2811eb53f3e37e861505163e4c15f81ff08c641443ac873e95f7084c1d2905c8c4b029c7e781f30452288c83e8b430f1a0fb4196834b167e2bec09083cf014e1e143128b23203206340c58b3516163bbc7888ef8a033032430f854304261f843d0885110e211d4770843d0a4a406283ecfcf03ee07cc13282130a621dec2aa8b3f10e2206c79c80a712e225bc832907d074e0e7c5618b0b0f7a41ec573507d8a62029c6e9507b851641e68288761071d4196053846308c241941d3839f15862c2c15f828b05023d6c5735065814e419456182bf05023d6c573828b1616062c83bc6ef06fd3f3e2a18213014e3b041f587550f1a0d5c1a58b3f1686288c57d8531079e04847708871109e2c8c30f80c90f4211d40c2818d031610f459a8b0b0a3a3c441c643498bde0a72137c10d0216007a053c9e9167e2cec3c283491f9e0ef458c82230726408c41688790aae029c2778a22814f0e4c1a483bd1632088c1df8ac30f0a09bc132813f014e2c8a83ac5211669029e811882b114a20b442987bf0c3e032423b86370c72414c06e8605014e3e6a808d0110c6d3f3e5a18b3f16760e4c4f482211f9e40dc58c4fcf86920e4c1dc83af15862c2c30386ef0a5a3f3a839c5570f9a05627e7c7851f9e3b82838c43d08e9413e16a82db0c520a82312c2170a3e155443a84ef020a413a1a4cb3b13d22cfc534839306922b0c2978624a0df3b242ab506d9e721ee2835c28f0bf541a61968f7b049a0b5416d828d0ece419e7628328a07b033423b4349872629a41a483bb207941962988624a0c7085482ec5310f950d265a18a6916760d24561905d167d4186383851ca0bf08a41ab8f28a0bb14c41c9862513d1415e08281568c4b085c0548ee1204a21dc0f68ec701b50d261a48b3e8c131bbc0c583cd0a621dec10b854310e221cc40d8f33115a0dfc1be81bf03821c6c38c8f1d0102179432180e30c1222543fa880910fe0a1c174868b0c4a220a1a4ca6916862cec298821707260d243e58b1886930eb458586ef03160f341ed85310ef6085c2a1826f04ca0e4c4b8896f0aaa21c4439881b1e6622b41bf837d037e1c6c7ba8f1d0bca190c071905720b2205425c81050692370422d8db6a0b704c41935059901221fc174868b0c3a))) (q (q (ReplayFast.packedGroup 6 0x1ebc8c9813f06cd463e4238beaa2f7099467b4367974e101c423886f114e20d43cc83d707a62f2c13883670d4245345f54847974e0f5c1ec8275108d45b63298f9ca283194c2bb4c5384da009c41e88350f5e1e6403483391f0d31462ce802707ae0f4c41e88350f5e1e648c98f87027e1a847bd4c2384b62db2609c1791ef52fee353914c97870f541eb83d9053a45ec14d486fa32a308c2c18c5117f621bc5e18c07856645b25fdc3d707b209c467b486fa32a308c2c18c510b0a314c8bf825b07aa0f4c603886f17f6463c60982bb228146562bf8bd084b709cc12d4ef39de6055a89ed13d1509464e0228068a3231a9c053518f87aa0f5c1e9836d15fe2bbc19983310876029c27d8a14a31b15c43395153827e454a8c5c6531f49462600580150229461e022814b00d121be1ea83d707b20bdc17a856d002a098a323c0270b3a01141fc82310bc61024419883d106a1e5443f87af0c8d218e2fc80990545191e3cc886f082a1934325864700d217142e3861f222e1dfc4318884a30b42e42e3497184e2060a409c9711025460e1cb908ea30315f43528f9a8f2f21043cb517f87ae0f648bec5b500ae098a8bdc56b0026098a8bcc15100d145de04485e9088945d604180aea2e7194c338517187aa0f5c07d865f05f945be40388c8a2ab0f541ec9154a2db0f541ec8348a2d7195417b51698b1e0af47ae5167872e2c328b2cac3015d458e04080aea2c305c4371515f8e1219e28aec3d707a605cc8adc6d106c545660eb8ea0a2af297452d839914d54556047829aa2a71a841b151518b3a453e0228414a29b16747c3514b86662bfa8a4c4d31f49451e0788114a28b10c437151438ace003c11f51418e660f0a89fc6531dd944f689e832f066a285a89eca0306622a2289dc0332273164c11f425b87ae0f64026825aa26f188431b511789d6445a89ac3cd0dde220a86fc1f703fe437a899c78720a7087c82946258cba1892898c6ef0e3542f600f8fff217944be3a182db051e09442bb48bf819a22fa896c13302f5439611080c921ca155a895c22907d544a610e815707e221d42ab5127834e1c1c28c50d38ef6434a892d02b07c5448e0c591218dde0df288fc3b51f2544761dc8ec096c31d645b082daa237088483a43158d1a04ac18a511986b244526b7c2db209e1d646b7511782461a0c26851158f1e3ca2319c87510ee22c445286b70e9e18ca78ac08f1e29442e19c910aa2270ce409091118d0a0c52800c5c32001443e09e84dca0e70874839510d8d061aca885c121220944260cb81da81eb03e407a820ca20f07847c88199054144163c0821d09e641ca881c3d503360832880c19b071d111e0ce84470a3543fe29684ef1f81429e8538408966b0edc59a5029844640a287ec53d0e7d43ee0cd8ef8a1f3195433b50f7843e3d6c3c38f39104e0f8a59dc8831675288e10987850a5e288a87ac0c9042643ce53490f19d92036a877cd1503aa3352876c0d104ae0b6a0a1c2210a8603743dc8ec70f4221dc0a185569f53150c27481231f52155a873d0e703420bd2875c0430495439e78890e705ed43a6376871aa1cf197428c50d78a5a435a09ac1350645439623a885190a221da871c0bd21c30ecc7c850df817a076a86ec0ef05e9436e09e84daa1b314b437790d79eea3f2c77050d58266136a869c5531f961c62820c77b2081434616d824f04ae0d92867cfff05b5433620284030a2d432e0f780dc82b31f740ac48558fbe2152864c34b1e52431e3ab875921691f6e3ed81c0a18b090c45d47dd87e21f72861c173022543061368638a17f00d405f50bd851a1d0a85dc3cd10361e841be811b05ba0c9a85cc799110142ce12682d705aa1d9c859479f88ee11d42ce879f088942de228851ca16b093416d90b3840a0ca2858c18f06f941a61d69068a15f1edc41e50ad907a1022855c289008642a63ce87faa14f171c852c7991069428e02d82430b7209fa850c7650e7d427e2778f68a13b1c14149838e8cb30f5432c509b8062012c00f50999cc234bc25c8e4e80f705bc018804b00f5425e7e58552a12b0fc441483e2a127162433b415b842e13bc082815b1fb54246098817ca11f088c3e5508d8aca15c433b508b8b2608ea844c239047600342b2829ea10f1b9c1c75033852240ca842c58b1eb9420e2c78240a0fb0a041c7507b914a18d20dec105037941e64338872a0ef018c06e50758192036a7abc0c91ead41c62c5827b030541a683e828b1d8207cc0fb9078a0a31d84828505583ee3b0281cc85d10e2155a819c2ed003d2d0e0c58b429f7f065c0cc801e9f5b090c13f4b43873e41da59fc19d03c12cee4508636966b066c7c94b238aae056e3e6815a9633164433b4b0b8c42031c43888771e723b1c4528f5b20e2036a573c7570ebe1cfa561c7b71139288e8318ee093d309d462b49738d2e1dca45fc62708e91966380838d0c4b19643b943818c4e0b1a053cb3b167e0e0445f8ac30c4a029c4b98b430a7a27a405c84651f161d024f4c625158625cc5a1853d0f0a27a457380a703c62c8c30f80c921063d5a4b9c0a70c0e25cc231845508ca38446eb8523073a2cd4585819d206525ce0538ccb19b20e8c1ce846116322c2c465c2271f2122fe1c089e915ce232c59d8b3f0f0a22fc5a18625101e2c644f48ae7014e25cc05e853d0c2a) (ReplayFast.packedGroup 6 0xac53b8bc50c7a2da424d8c4296d3164c5b48678975b481c5f687710eda082c10487690a96165c2cf859d1086164c5b486790ae2195422680131e962eb43a18ef6978b00ac1fb85e5055608bc2b08f0b0f6614cc8b14a77845e00e45f6854b0902313c2c98b690cf218f42b88561089a1ecc00c8a768c83190425984a1187919062f282ab045e15ec60e8bb318420ff438786411e152e8e0118f9a8a830d9c5f6820903f6152c5d180390a8215e42bf857d184a315462b845716d219e433a8571089a006408a835d00f213ec0c04b69a0fe1d8c3ad873f077e4584089454186ce15040158b688a832fb41b3854117f129de8b181ab022d150622788350f3220f43db8ba3007215049038bc50a96309460c85c70d4229dc62a859320fe19dc152857122c611340d58019022d29de3508a770d4e311c6168c089833477c61f826518ae128462a45418a9a167c2ce854097f310245b4c44f1849140e0b7811286cf0d9c5b48502976b116c60e4b6988b600ac5e94a778a9a1a947c3914d0b3e1502537c2a5239d140e1b3850308c22fca281cb9506ce2fb4281857b17b62fdc83f82a508b627dc537450386ce140c5ed8bed0af627dc22d8bed0af629be2048bd293ef178c04189f58a9620f441b87b713e9140e3318b9506ce1db410582a5055a0aac5ed8bcf177600e40ec8117048208e400c85650b2a099414f82db1ae609cc126850293eb2264057860b035647fa323c59f008609ac1244541985e35b45da45038eb61da436e85e301062fb42bd8367172a477c28f820903f6044c08b813f030203bc26f84210c8e2da422285050a060a942a6854108f627dc4fa878118e2153c53b8a6f10e218bc1e7868511052da6426883f0f5e20cc2048c1923262dc2323c57b0a822da460e8c2916e6191c5fc4c2b8bde0a825cdc2230f120f8c78d8f6886cf0d9c5ca4b8f8a9a167c2ce8b8f1ada2e6a1b3c36717d230ac21491df1862124c2548c429863312c24e8c3a9817302c35386a51809302e62586ad181530b60b98fb2985730ac8ef8bde985730d45f4485590aa11d260dd06f01b92ece2a6859f0b3a2eac6b68c18976335b421d4b778a9a2ec46b68c2a908715345db8d6d186112062a6859f0b3a2ecc6b68c2c86cf02745f691d9172a0d9c42183fb0106306c61e8c210afe00ac23790ad081220cc41f8c37088a11fc240887f0f2616745bb8c2c986f17a461b4b778a9a35b45d9842500862dda856c22f186f486c5e04c1b983630d624d8bd2983747645ef488d805602bc3db90ac908747646198c370936306a1b3d1d917da1174214842d083a0d9c6198c35092630da1b3d1d917d20d9c2498be486cf30fc61d8b73185215ec01180450b3a48841b38843111a10521b3c84906cd22363d4888d00d213ac2e343678f660d9a910c26518ad487e2968b3686cf22641b3521d81de0bea1b3c0830bc611141b382a520fd0d9e0418366a4370acc83f521984f2409a90bc593242946ee32a91baa42b00cc1205213808e168c209521183b2044a907c1ab0225483615c91fca4170aec12052098b063a6a8b0c20b240e1db43a18c570b2600e43b882090eb61da42a5811700320054077844d0ad615c477b867706ba458413f52078a96481604c85f90899480e07792018caa0bea8ffc7090a7d11ce26684cb08e611c47b851fd8b263d728fdc54d0a9647528fcc32b06c547de01d8114a3eb03bc08a4a758caa19e21c0c0cd070127d62a68a75015227d28f9c4fb0ce947c610b91efa3ce15528f6c7b30f5147ae3c3861f043e406e80d83e2a3d31e1477091e79ff218e28f2c7b30f35406e80d882a970720f43d78b832325478e2c78182a3c317bc30b51df8a9a152c8eb51dd81de3de28edc4b909462e345c291d98ca631b28ebc0f1091547562028490a3a7163c8134f57857640fa5c1c8350f3220f43d788330f2a16748db80450b8a019c30f82191ead2dee5c18d6d16f5474615d91cf8b1e40da38ec77b0e39473638381a7071d28a61d2839f1451472e114835b1e5147262a1852d0cce1fe47ee86b2a38f0d4419451c5a14a17128e1c6ad04d2171a8e0c047049146fe37d851482eb01fc3c9416782ea059c10651bd833a14728ddc38305f546e604180450f2546d604191b4a36f16740228412a36b178c22151b38bca0aac56a51b1862e09828d7c6fd0e7546b62cf90eaa35716742e351a9862e0be2887c69f221d469e14881a3071146967e787a1104d468e3688cb6a343163433c519f829a01a28cec00705d5466e2f2860aa3330e6455b51978da219da8cac6d10ce922e641788b8901b0bac40687e4a31f15948c6517f87aa0f5c1e98aef15e20e5c52c517b8f4620f267bc14b1409308e5d38bf510de2e4c25c8bd097ab0ac48aa4ba787aa0f5c8b5486f87aa0f5c86e4847810614042224367815e14ac775425b974e096c1b3884716da008c5be484786ce211c0138c23174d211e22f8bd086cf21bc1b3884719ee2fac5f88ba704e2096c132918f11221eb45ea8bd116da2f2c022806902a245ea5eacba722fe2f528c7cba704e209948bf8bd117aa16742bd85c717961ab48bdc42917c533de1b3845d17a131463fd87b522c521be5d383d907ae33da1b3cba704b62db45d383d707b245ec8c78ba7080e211c43788a722fe2f546288ba7080e211c43788a7107a)) (q (ReplayFast.packedGroup 6 0x48d60139208a45b088c9164387870e02548275233870e0a82918c08f05a948be1d882fa90633da478d8830a45b1e2481d8830a45700ac914c59f214d489e56292258cce029a911c019017d4886126914281630d6433a40ad8d0a1ada000c0b1000202b290dc02700ce481e3d388a6a3973f742ab51c99076436a8e3c2cf0c59471607982f8a35b4714204517ba2f610228cbc16f07b9210e01c8238862f0c5c42191b088af0ff422b50a78afe429a897cf83225d2c8e10e8b229f5308747d450d181a243423fec2ab0ff93bc62ba8ef0981314846045187805610227dec7771f79079e27381e6989f16946274a3d947628f2616c22118592f6e2738bda9dd7160c7754b6181a22d828b0c21f15291f2e11087caa01f14a480747f98a861fe2790c3d11e4142b615590ac988b04e4622515f84d646b28a1c131238d448e1cf9122888f14e42234fcf842a3f3a534c21714d1222e117888a90631e244184ecb80663b2a6bcc54b1af144761e183c903360e4286dc57f114d42b604085e5050d4296827829aa13f3b9c08b50458a42427a81cc69f21b5404e2d285a70ee53f16113911c9f7b13b48e44fb38d0a0c4a7d7c58b04fd3d2e1d98f438516473223bc55510a211da765c27d1e853a6e0ce851898db1bfc6364c7183fa07d40ee4c6d833a120c29c851898ab17c42264c4f8bd6161c2bb4c4d80a20832622c253065130fe2cf8248987b09f48094c378c4a0bea619c21b02ad2406480857697f3139c5fc4c3189de14bc6a94c2f94ba041450b4b5b872e2992520c39714c128f651e8a41147a13945ad4c2d818e43c477048c38f12230a614c6070ef218da612c0c90c3e11da610c08f054130663ac87610e71305e3c586da982b1e3c8e54c11844e0fba606c61f23d12f3e24c84b1095e2f3c6134c0989c222f483c855097f31e048864bf38c860ba25edc781043a40e488b4bcfa3b230725e4c6550ce52f1627d867697770abc3a14bab8b262eaa5dbc593006e2eae138823e970316e4248823c93ef075c0894491978a16e45c089f701fe15342a58491175612e47e28bbb176d2eae2a6854b175630745ddc2710916450c6364baf8ace08fa248c0ff041215343b4854b175e2eac6138c1d09621014248848b18da307c19380150ada2e441398260975f03fc104854d0ed2152c25c84af1f8a2edc6258405092231b45c883270ada2eea4fbcb81178a2ea48ec8c1d175e15fc01684af187627dc5bb8c0101fe2dcc7de8bc893ef476425a8c3d095e30ec2c9802d0a961b441388bd70cea08fc11d85710e62003401b82a5187e11348ed8c3313ee10225c0cbc501fe2ea40fd82030946127c25284991756309c6108c1f0b262ddc5e786d104e232dc11f8c0d006e2e040ed80a70366291c2e18a66979f2f3c2bd846118492f5e2c99196979f2dc401280ff1f7a2ffc5e4cfb304da052c3508f9a978b116c2148bc523b22f2462784b118892f2625b84ab18952f165e284ab093e30ea5e2cc3d093231125e0c025230d2e463ad854d0ed22e425dfc2311f292e467de8b90977b4764255849f085230ea5d4c54d17ae35b45d44bb388be10ea5d6c3b70e792e86077811696ef09cc89d4843802a0be2240c59d0b3e12045bb884317592dee1388f62908716742cf8ba10972128c42191d9177912062ce859f16f6210c8ec8481177a12545d94b7b8b3a167c24b84b1177e2ef2240c59d0b3e16e48ec8bbd0932124c1b3848108d22dea5dfd1df17292ef62a68baf1ada30a25d0cba117292eee1398fae975b10a45d94ba18b722e6607f823c97231b7427e4b7b8a9a2dea5c7c08f053d2e363688c2c971313c450f477189ce13cc50d423d847a118c3b84b7f8c9a27d62ce8f0a8ee30d9c5bf45418bc621fa280c2211d9508f61b387630eb6150411e87390e7e164c7b38b7e847b2e542a083670a0208f45bf877117e62fa438a8bce8ee31db43b1820b0eb6080c15c81d51ece3f8c6b982db07920f1c2b2856720be0d2c7bc867b0032411211ecb7f0ed21d6c4fa87710dba1b8c2c9823d02e22da605e811293eb00e43ad81fb1f162da43ad81fb17111dc63ad81fb05723ca44fa86750ee12da61f789f50ee331545b48c4e847b1dc401c875b03f63ca413f89f518ae08f462a8c4f05722da638a8c168ee32da433a875b20fe164c3b486e30cf215b432a84fb0ee12e2e00a80bd1d411dc601c87710eda082c10481fb04061da40898115002a3bdc3a182b1055e07825b4cb690eb607ec5c68c55189e1c5460b82b91713075479483c896d31d6c0fd8f2913eb2da43878713171627d460a4b69971231343888c1113eb0ae40ea83c88c830be41c84501972a15041b38bed0c820a945bf8bf317d20ae4158857b179e2eec280845517b514062f28eeb011222543fa883f1d7211141b68501179247ec5ef464180723e2c81b859517d22fdc2598bd28a830d9c8b48b7e88af03a4326880c86cf0d9c229836717da15043208b69240e2e442bd8457173200ac4fa4b698c820d9c5d08b69174a12cc2278b9896d319045d085410c82164c1b39207172217941558bed171e15ec2278b9900562f1474d863d22bd19062a0836708a219024fac4090bca0aac040802b13e929de8528f868c83113c903864117822ef48ef849b177d19062278bd317da113c8ef8641175a1794155857b07ee) (q (ReplayFast.packedGroup 6 0x2b129b8ce011bca128c68b536f9bc637fc2518d14a6db0efc30a8740a6c330849b082a0a6d702f40f1536982620da29b3c381117e4d964298804a6c72e045f65361812a07828f8c78523e14d7e0da81b91a114d6e200935a96a31e143bd8b50a6bb160c8c341e78a42079a8e3c5f3238d2d3e3c08b4ea5ef1dfc97b52678672499a953c69f254d40f6313903ca05f1bec81752578d3e495a3d3c5b50f4d111e3818446a1f70edc87d44738a9211ca42ac54910a92036118880c94f34c8453c52eda6424bb2996d32d24c14d6e2d68576a6b34c9c35486ad1c2d4d5e99d84ad095e346a99cc8cd1a7612bc24a8d509f8712946714f55a6723d547e15355a6aa346c2598d0aa6ab12dc25a8de884bb16bc12e4ffb8f0a3fec31b5017a02e4cba9a9d10f09f9471e2d791c6a6a332046e1826b1ab54076111901ca4ff085c082927ea69f405c811534b84464d2a9a6ca9b042a293a9a5c2171495405e80b9328a69312cc24d8caea68f011c7ca4d279a4a34ac2508d26a68b16bc12f53439c3212e468c5341a68212e42518e40a68338bc2528e2898e74d046348c6b094231ca9a0d3410972128c65753419946129464f533f808609ac972533d9c1a12e4689533b9bd237842588d0aa6733f0c25284b91bbd4cde6448e0904d635928f7c78523dd4b6e16792daa6133b0c0c0406b914e009c0354d61808a010c6b0465f8cbe4c2222bc22f06da115a99acd830556375a74ec2a71d3a3642996c78523cd4a1619c9284946728cc278932ca66703d424553319a96128469e532f8f0e0f8a996c4ed145d4cae66b86a719b54ca63c386369eab3d546884ff99ff218d2993cdbf1c121a9c70650118f0a4042618c105186106f610881bca64b088c3c485571e3640a2991d01720454c8620083ff08754c7e145819b07660e3a98ec0f10cc13d065348f4116854c6e2d6862c97f31e0427391cb17f14c6603c827ea62f07f4102809b1d850de616e8378a62b199c276852d21a5207640e9122a627011c125530d877e1d843ac853d261921ae299886a969f1e0c5a74aed8192031c57648b991724432988c2230aad4c2e1dd930aa61f22b438b530d8c2a1cfa985c6150fd54c2607d848ea60f029c4ee833f13794c161998ad8a6072774053833313b14c061dd87eaa5ff27ac1d289c49e331d843ac8f189ec3194c7b04b4f8eee2d3a84bc531212d4bf6148809aa5f716b420d52f9a5c22c5a97bc7810f062d2a97ac5f305454bce00c82faa5e3004c00582531d8a0162778cc451de14bbe4a980a7067e23e2976ca790b5a10ea975c2bf071a0a8a0e1c21703854ba65a083a514cd4b9e91f8a5895eb1a0c57a52e58b06486a971ca55074a2ba2970ca67072e2c2296fc6150e754b1e62a846ea51f19547b0476f811a022c106438788ba10ea168c76f0eda0b3c16883869e071dbc3b692c7251e3c0a96ec00b001a034a96dc5f3053d4b6604a820ca5af13dc86a52d589ee3cc2969c5a50b5e09fa968c00b048149fe277852f24fd4b3e0c681f0a59b14940c68ebca5970ce456c52c9844248fa963c5f30539413e00980d1209d3bce34181231de61ada962c105148d4b0e01b86d29fd31f540f581051fd1204e19c8812a583214c41652bf89ee3bfa95ec2210aad4aee2b685710c594a16090868525094a0e5298397156904e619383250272097a409c21d25063f7440952b9903e0df2409c4f30f02204a95bc1f31d814ad63b0875921f94ace10e8fbca56317ac30b52af9fba1ad2956c4210fe5494e108855310ea21cc1f88f3324a6055a955c5a50bb54aa63bb86670d651f3629781050aa21f340aa52a7827a443c32f832aa54b093c02c52a38cd23c2a94bc35d0eb21d9c94b52a1849a0d4c13f52978bb24a5a94fc73b08c21cf294ec4050802135294dc2cf04fd43261a590c92217093443d48139026442c85180ac8fab13bc10e81050faa3f6a93bc6f5032a142a3a3d27714151ae632986768d6b1ae43a386b4a5330674247529789f61b8a94ac19d03b94a4e3338718938f085c4e352918a6e146a936c4db24da1352947c091053d4a360828a54a5170874090927e86f71bbc1bd5097a12e44c2944c77b20e54a1e55b833f141540be29d902ea3cb479405752859de61aca941c4f325031e042ab527f8faa154293ec13d06551c7684b871ca4f704ac2685279820a299a93bc10514a53f9e7f38554a4eb0d3c36e5273820a2962938c77b0a5a154a937c47b09a149b609b848ea4d70484839526983d62342933c1211f65499628d851503423e72931c7811027087440952618f0a155a92fc7850a9d204e88984f310250e1e1c3820ca4bb1a1419c86b68fbb1f740ab525b86622aca385c70b110549660d3819f091d495e09e8328a47b1d843ac83b70e7d47062d191c0a1d303dc91e47db831a1f6c8745255877a294a929c1eb037d070e2988a691e6a070a928cd6d1e7e0b52927c51d0a7d493603c8f7aa497029c4de833913b149260538af906722882923c05304c1491613c8e22969b14dc39c4a33946613bc5a65243834e0e423d3c05704bd01ae3d3806aa46f014c91b52418086486a918c0cf24611f9e2cf86470fce1712521ca43167213cc5104a4396ca13bc521523f8d0a3ef21c3c1ff070e0b5291ec38505f548ee3c0821d09e6155a91cc7ed108a389a91bc31d04c1) (ReplayFast.packedGroup 6 0x1c0aa46c5392901522e0fe81f503bd5226473948780c62482746c3ff080a39d2743ce8d0946355a73ace871cea12847495485817a11baa41c49f093631a2a40c19d219951fe7519008a8fb480479e80f71ddd51ee1a783eca8f30d3c34a832703ea3caaa3bc65b091142461aa9090a8eb21c440d837aa8e708948815471874a455a8b3d16722ad4a561129294a8df0e6498a546da86a3cf467f546b8766326a97ec1a325f951a610b85251fcd45061cc9130a08314c410b90408bdb100420b9141288117ae2f585ed0ee550fea1f8ec0a8cf1634a0d54658c26183c2bb54638eae3ca293cd279144119863aa8660a8c31a54a2fc78b0dc551760fb87590e85516ea0f844ca8b32be45108331162d515e00c8114a8ab04dca2054538dc61e2c33c54518ca6123aa27c7670eb21b8aa26c66d0cde15daa02c3b91f1942663c794049a672cac59c84e9144134b684c944d1a5a12b4699544d895e12c472a4aa989da138455451af8f1a46baa25ce29092e38baa24c2af1f15511e39a93b0a88b0a7c14d85f70719510e13c913aa0cb0eec83254418d261362615c5ef185550ae2b8942aa87f07dc16d543d805a1022a1dc57f0b3e46b2a1cc2b1171d46761b6919d051130ae615829d01220b6aa1bcf3d0fe150d6099869309f21362a10c18d284150ce10b85250aa90ade2f782b7184150c619b8af0a5030884940527d8262491a125c64304953a761c98e9d1f111a7e34f927c94ef29dc86d4c5198a246caa17ce1919b60aac6c9542d85261c141c8542b851e234a8e1c59f238545e60a891929083010c8bc447d808a16741fe80230af608bc04085e511021f8c420879d08fa45428bcc26722f150a67cb85c6a84f164433c54258ca6143c24752cf89f64fc223ac0c9042a0f2c2a4932f23d620b49678474a7471a549d14edb89c61ada23ac82b114a20b442987bf0f0e087c9d2861f019215ec23a80db0bc602a404f860b1db64f22a11c357225507060c5839f03811f6e29587daa7b71e3c9ed5421842e14947a990790a15507e2b285710cf1507605e81e08e6f0f540fc820107a60aec1e087370785506e3298678a8330c048bf541787763b024b9c54d12e550560899374827b04f434f87f1065609341b45361a1f60e343808678a4173ac4755822522064d820f4cd811b420db46da40df8b1a482a06cc0d903d2037a9cac77f105220ac45888a5272a1adaa09c3cf02421f7aa08c4ab0952346aa07c1f9040e05ea42cc553098621644395133819244ca286c55520f214323f5c6fd0fd550361dd93caa817158c2b686789ff33fe477053e18f1e4f8296cc29b01224b62a04c33d1d7d501e12280c70c4222ec83680dca80b0d3c34a86e2a8071884a00c78523ce4e6a9a0c78516164e6a288c5110911349e9a08d26a7ff199c54b53fd8cbe443a88bc47b222d425610d9094a79f03a49e753fb8b9e17542bb4e998b0615fc2c28e98a7f315ac2b285daa7ef15bc2b485daa7eb1a5419353f39f7e076a9f8c07902fd4d7e01481b3015d4d1e7738031213e04540e48efc9997086c10f89c085d34d7c65d81b71995092e2cf830104d2171c4448ed71012092c00282e89c3f08b49a34d23898e454238ec77b0e39348670f8d230942348270fc4b90946387a869c531042e434a9f7d39b1e364cba822c521208a41e445e53ed8a4e22f29f5c1f51e51219e34984d490bf219c42f53e987b218ac3b953e78ca63bfa9ecc031022d06960d293d8a7cb04cc9f1c22502f54f861a78c10a7bf19443298e9aa7bb069c383838ca7b70d6c11483eea7b3068400f50199e724062830c1a720c14f5e2a18549163d1c0e29b85148dff1bfc3818576a7ab0a949e353d38f2a45429e8c7f5010a0a240c78792a79f193417453cd8d5a172a9b6c53d26d94f2e3c683eca793178c22240678046019a629c59f008620cc6298ed721d54f1e01e859504814f1608c8ecb0b1640dc13d817ea78713e49c6537b819a4dea9e0c3d70d2a1dca5accb5904c54efe34d84daa77b48944bc46578cb6195c3b953bb8d2e1dcc32d84dca7730abc9dbc27b02314ed6328864f0ee522e610f878311720f8a9d9c213074e02a40e053b18b2619e29d7c6fd07214eb637685270e2d3fc610f83a307c130160668ff098073014601820ca757189c12288baa0771e24111903b07c54ea6348868f0aed4e9e31088baa74b187c31b5125856642ca723c21f224938ae71e8e47094238aa9d1c35520914e8610f8063224b449406e539f82461a0c3c183e310520fc443088b11866445c25286b28f9f1f3c99753998b9a4e629cec6fb0dee1d7c27a8c170cde49b420b8f2ea7371e1495e53998ba63cba790c78b0e711ffe2e1877f018e3c8c3ff8f20a72f1dfc95e887510ee22c445286af272b1d3c31c5393867e3afa39bc73703b94e465e88be3094e2f9a9c7c66d182d4e3634984daa717383470984a71bd14e262d88772a70f3db40ee53859b8237143878dc69d23126c2598e90a707043408583d91ffe08340cc826ea54b01b4952538186a23aba9bfc21f07c14df631086370ffe0b229bdc627117e4d94164516f8a920f44313916f05914de630b846ea6ef449406d5357826205e273cce79093e39c28c6c58d231a185a99ec65309114cee9ab933d26754dd69aa8de31c2612e468a5373896a377a8cccab52332))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec47085d9136a16e4476887b00f6238c49f9079128921ee20088e11bda322402283ff1bc210ec2ec89b50b72248c43d88eb11de4b9430f82232021248e4cd89b10c3e407243dc8ed080223846f68c89008a0ffc6f0843b0b72248c4cb887b066647aa491c21f004e4fbc9cb833f0b0a23c6903806890f7265c4a2898323d60934196833f10f63ab448248ed880223846f68c89008a0ffc6f0843b0bb226d42dc86210c72228c458892311e2486c47685850d5d248ea01896691db19f4341929d11d9238620083ff087616e449288e1124e445449151e78ebe1d5436f51bf87724f6a88ac78520f34e6c30f91e68b47168c989507587fe101469d8e771aab35542518e8aa01f1b74804c75f0e75261e4c3910f134d30a61e783d112750b8626f933882b314c410b877b09c2403c83c855280f7254c03d851f11ce0564170891112aa25b430f9009124241d44548c291f8a259c3c791e90b86029a614c96d12aa187c4978c290a7a25e283ac51f10f23b844b3500991ce25b4113851f0aea15a42b9880f223225e433980a70d0a402449786170c0e4ef470c50098ef2255430f854920d225344b3913510e23b82481c3af28fd23f610c90768f831dfc3e042e182b20b844a947c18192187c2e187c085c30b84488890311f93cae18f82609207252c1a688f891fb50144c7462385f6188a170c2e1101e24423e9c22722310b862b480110482239c2ba801d0802101483482fb1296443c864947912f2256c49080a7024613ac03183412512259a0acc95300f6239c4818f2b20d20b843e9894b0aea007417d8401080a443c8649479290e084c4aa894d12b62484053854901920f340c58123068213ac0ac47d385c23cac83488e712f21f4c4a648c78bb24c823e9c121079e084c0c5839f12aa152406487a10fa621aa170c8e705c21ff6064895485c33cac83488e70a3e0b8447c8575003a0bec4a5862384520d340989463064d0b86311906905c2062c4a646238a8615244cb42e1a0d2084c47e887d11f23054170812b20ea29a44b342e1879e1e840f887d3103e25344bc88c7079e0b041fa86ef073e07045a1912305c2255405387770d0a523c78e88c90c461ff247ec3cf05fe41a41098575002e15a42b9856f0802101441087df023604ac804826120ea433447e89011686137414090f58ece0b5a866d49312b541d64859493134d402647c8401080a417c3ab84dd12b53cae49788e70356006c00880bf1e551f6e4bc89610ef2181c1d387da9e5715a42b98617015225b466c860712f1240e481898f8ad20044120490392a61e341dd8ec103ea5034196906520d201ec47382130a3e100420285371e5615240648903131e24141e6818b020a40243ee84df09ca135c4d150098802101409081231e83260c88789a2920700740d580110222240c7a088fc92070f342a4801d0356004408882130aea15a42b9856f080210147a08903120e302437a87850c3e3b84480887109ba19f44414f418aea0ffc202810509de3d545eb8d129e5710042028989132e265447f8c09020a13bc4c9928b221e25f24dcc8e9221e23b215ac7812476153c46e84e7292623b203dc8e712a601ec15a49b5937226c43c289b493731dfc3c089ae92533aac16d47d784424042304c227222914ae11383bd1e2d01ee407852b0c12089c2ba801d002e15a42b983ff0ade0044201861700f60984795867108de3d041f5834d125101ee2958227003615cc03d8f2907d61d641d789b880f714ac00d8d6f0ad215cc40786170c1215d41ff84030cf201ec3eb81d508dd01ee10581ff044e0f6400e83ff0022100480481df0f1e045403d93f702e610ea4dcc2a105ad182629586090aea15a44078227223219c44dc83eb1e8307543eb49b98aea15a44078227223219c400e801106ae24a608a87d787fe4dd2304c80f0ad215cc1ff840326f114ae00e8011077214aca11811526d514ae05e8fc50eb2089c1dc83eb003a005c2b780111d56078c16d8261069a045215ac95300360044a51809d017e41a44888609056a14ac7a09025137224a460a87d6925324a41ff84051f6e242c0318caaa04b15d42b486789e8315d400b85690ade1e3430a930b281a0eec76087610e8207dc16d8261069e19da4dcd4a913651f5e9fb8929136e26e42e18e0e8a5714ac3eb42b5a9560ad486647d784261f5c0e0898f21ea26223ebc2130fae3ccc763887314d241d44cb4609a0d202744b3894d0c123d042928979237e25827a0c18b0a8643241098f410726508c812855510fa252c4aa88f90192504a812c7750f020fb41ac80a69e83062c812896c8c13062c15283f529420e7c5348f41204a08bc30450cd88061014866851503fe1d843a154ab88061014866851503e61d5476054a98a4a26b28dfc403080a46faa53c61f2021528ea51896ca94b182453454a387fe100ca51846f294a18544bc54a5a94a244295bc78d07624adc77c54a5a94a02a449754a587fe101466a8cd109363332a51c5690ae60ffc201870926f20ffc201846f0bfa528483487791222084c4b3855510e622b4a47894c8a57528c29585311351528e48b852312295286299852d122d527e3c987a500d1527614582bea93704cc26b549989ea525e349929ca92b0ab488d549388021014a48c13309ee135aa47c39f22611c0e20184050df6) (ReplayFast.packedGroup 6 0x150c49f843f05fe21c44278f3910f215242ba85690ce2100c2028815102e3b5c41f850520c21bac9038885019a22fc81e86ed22ee168c16546eb880a0f44620894308f62502282c2b5014e0fd446c893d132222142df85bb0dd61ba4440443f856a253448480a712f214b44808875116221e43c085430a9210fc1e7868525520ccc03d933925ca221221fc4050806418448480a712f214b44808873115a4ef43c089810dda4eb438c85fd072610fc03d83a50746244c4988441817a527221fc5750ad219c49de80a70f0225e4484852d120221cc45693ad0dda21c4427887510b621e443e85430a92005c1fa856f0802101461482631276189c06688bf207a2214220843f0cfa1a0c33f868112fe524c26e88fb023608743ef8505032212ec25f8d7b0b0600b470f490b8aea15a43388909003a004427e811520e9150e05385430cce267a2a1c2b5014e24242018405133e26244cb877720c2150c2968901132a21d4438887310f21bb443088b110ca22b49d6890b12fa1a0c23d84d103d63f5a485c77712120f3c34286af110a18bc4cc48eb8d0a23aa480c7810a9d23162ba801d05f243ea412c401080a262c887897a8a1b1d7c39e4471a2823f2c7b442b5928e24444b382b52902029c48587770dde15d42b4850d0ce20dac484801d003615cc333852d130611c403d82fd054638846cf836d0e32209446248eb86724aca15ac51f0a72246c23880a712161ddc1e68909080210144b38543130601ec475867d0d0a41e426e893b032a046c0998901043a154c43887a1130a031c15a48eb8a3e261c2a187770dde23aa4c3c98300f624fe99c89b1127d2386470896c93071bbc111946e923711c448580a71212246c4d18f411352260c46d885f27d9209643c854e88e31004202910f1342029c48587770dde15d42b4850d0ce20f342018667130e268c7a089a927da11ec4128e851d0622142388996930f1004202910f1237256c05381e712c1242e28689b30a1a251c48d8993014e261c1e685430f0226944d6852103ce269c48588711106267c30f89b6934b14344a3948d1235242e3fc821d2926242a4c9c403080a1b9c37a91bd1359251e2ba85690a1a19c41ff84051eaa06ac4a2450d8e061432499c93912960914490491987fe100c30a94848a1b029c4848401080a26d428689af1356079c29089a5221e26144c9854f10ea22c448c807b128e189c4cc49198d0a242419988310d660e541cb866312664db448c4993880210140f389a5221e261434286f50a861484475c3cd1212220c438854e8a1b2584286896691b711ec93d450d936a143415ac6f50a8a0f3405381e70a4226e434288db110621c415a48db8c3e23aa286c1950dea0f341108c09014e24249cd887110ca08842a287090a421434285847f2682236c9bc86851106187c4c9537992124e6c43b88a510e208841fa9379110618dc8f486810bc616fc3518f0b27de4c3c03d8940a68324249cd887d10e20884200840526824de4441867d09ba046c3ef80c912f94de630f897ca68324249cd887104421a14441861f0c4224fc03d833327dd4ce630f8627128d41e620084050d061a1483c532184521e341dd83eea6270cb49e5493d879a0f4449e52ef865a14ac9774987880210143418986a61f08849a052e58806101437786ed129a41844b04d958802101434186851b2924062ba85690ae615bc20084050d061a14480910f11f54b3e1a080a6a53b006c2b9929d00f60a7c4a983930aea0074497839d074e2534488819b22020e243aa82f9069a304294ec3a3125d3f1e1108fc6a5131dec7f88f1b2579481e2018405110644d4376893d20c2250a8b3c75720913d0620084050d061a147a049a18a8e15144d05115873e3fb24bec401080a25f488789929373100420289b8930f1a144c349418802101449d910f128141e64d0910f1301407698788729da71e34a0b4e95893239ba72cc4931a713906a2584ad092a3902239c64d08e5231e03c88c69c7b170c7714e2786ba4b3a6cec7870c7136660319406921324244ad84e112cd26c631089989213137c6cc94971362242427689049363137ca4b84f109de26c26cdc6950dbd36662008405293536564a5910f12b534be34a832497f71b840534be181be110e152898e81bf037c1ff8de081bf037c2018df481bf037c5f0887b088638f42ba801d0ad20044200823f048230f4132827905760acc6e89187106620d43fa879917f63ae41b5836d05f636aa5fdcd991b3636545fd8d9c81bf037c43d8569002208fc5f08e3d010600ac00e9187107a1edc05781ab00f23de206fc4430022037c5f08e3d005634bc2048083107a1edc9af8d129a5f101472c84a31a5d2f8643d857f203a09f4704447381d20db41758ed31d71110e43d84430b0615fc61e8e948887382c2f18e3d010600ac2b4801108124824419883d106e1e5441f87b71132110c9e480ab015e3c24376818d04261de411f887b080210141398ded1bfa2f846b284731c4d40762b48011047d3ab60cd83889c7b0ffc6f084051bfa334c231849b1c0d35261e783cb0685266ea389166928b00740088116924f21ec2028e3d02de35223ded0630f7924963c783ec924709d413048ef8b3a29da476d3d3106521ee2b4801110f6099411f48e38b06229a470c61f12a921ee4b6840107fe)) (q (ReplayFast.packedGroup 6 0x1cde8b4873691cf099c62948e184464fba440c0d125490b46168888091bf1e2498848dd8f1e51ea288c65b0a21236e37d929091b3088c66548d7843e4cba46ac68f271d233e3c48b50919b00447ff48c7842e3f9a462c77b212d1f3610887cc917f0cb49ac486b842221aa440c5f31e0521ee34c8ef090bf374c6e7849b1b910df679c88ba850b0df4142837e904b43c42aa481786b224922d0c227167d0a1614285a0902b08a478b47fd8b8618e23fcc75920a90dde09993c2861f0b543ac81f71e510c361bb830d061e3dc23edd3af07811f3e3be8ff08e7b03247234717a0f622d2381c39926fd1bae19d93a08ce3217c45e45758c3e4ca22b9c32506461d5c9f5456f8432018c0a94569843a41622a9c61f002d152651086071449150e35e86c90ee5125e25a84a31c7d110e68994111a2910163b387590db5100634885b685c334ec46682e11aa90ffe25684971cdd0fd625484a7092639ca174c5290a6614bc5b140df85d23fda03dc39f1635007610b8215042627ba00dc14b029e322200bc78720350046008840112a500464b389090886037c00d84fb11f20044132896d0f0a006c3c7807b1212110c06f801712b624bc09187d51222089c1dc948907ea0fba008c9090886037c00d84fb002e15d400e856907fe00442028921022a24bc1ac8d27281a19e2285c21b0f9e30ca200c50b003613ec2a184011209150e10d896d002e242447393ef12cd142e4848be08a1310dc20143f580360d6c3688fb707e9133e1ac940c8803005c484903a87eb00741ff8011080a045463943438d1a236a088c46303b5005e00b801b022213ec4634017802e242400d84fb17c1005e00b890911e6241446e8907273608843c28877114a23fc1fa861f218104a61cc94748223005c47c407ba932006a00bc13f065a006c00e801707fe15bc0088405131e1004094834300f6254c1319405281a04448128403126633ea201c5d904fd04a600d8909131e0a9406f8129027e0cb400e83ff0022101420189530676133c36481151ea9133e20189530036242415280df09ea006c34a8575080a24844b3894d12b617647f790450dba24444b08d792761100e00d8575003a0beca3c44019212263c152843701bd0fd60648c1a86870cc44a5419390d241b445d41918ec21cf2094c1290662252c473834302520cec10d8191121224844b688e10f0e064c45486390b720fd402d80dd1d8e142a1fad2a10035064e48488792736259a0c8c955068604a449c81910f12259a0c8c40508064184200910f1342256c0918961121214240c68191032624441fa8381100a21e426743f586d624241408b3507ea142e43b84ce87eb25e431388d712120fd4763896721ca4a2475c88690ff60174030879c8a13086c1e589090f4221c4267d2bd12cd11061e5818d23490d0e3fe8129066223a4094833b06860cb42b48011124242cc14582408687239c063893882530cb400d89530f1e04a41f642b58d2a0ca2094c405080641844a9832d0252006c3c782b5075a0d0a21fc77b0aa50d0e4888211125e239c4b680a90fb50ad61d78c10825311044a9401b8252244415a834321f6006c09f89090aea00742b480110802101433b811505f24d4c83a42b5856a2532094c0a712ce1e0400d8343056a24240948fdb0e0621d44c68861087e1f5419c9117104910fe00d82b50242048c412412986861bf420280a712ce1e0400d813f12121004094833f1fd21f541d0811b01be13f41c984dd0eae10fa094c3430dfa254c3c683b1025210fe05389670f02006c09f8343121210042028fdb10ea22c43ea815b0236016c43d84fd09ba19f43598663253d04a61a1895307624c4a00dc2b5129a259c1a181290a7a246400d8573166a0a7c03d8909087e133c9778b9a899f2fa400d857306862cd414f819b076e1bf41ea89090aea15a411288c52416077c09886771e0a3a3439e82cd02e6459a21fc3430e0614844b0412986861c0c094843f0a4214bc48a443f922e14a44d44129814e04a44b389090f021fe47ed822111bd04a6267812908f610fa267d0cd11f104a609488f888830ec49e54129a19a259c094843f86861c0c4b04129814e1e04484887510c21a0c26881eb10e2219400e8011080a142428585e70de210fc22084b902521a9c2678435022e3532267c909080a21ec21c8e88825312e40538669121221d4430868309a204a426788b1003a0ffc00884051db616742a18d3b124e04422a1c3430e120fd42028437128a352c635846108c6009c46790db1a9e32fc419920910fe02a446a4505804e23c2220c40507fe377a21fc909014e1a0c43a88b10f02218426786af0b3a21c443284d103d6142c37885090bce216c1fa84bf097600b42bf84091066235c43f434392ce0d0c03d8401080a10fc8878909014e25e4296890110e622b49de8781056a2534972890b0e321c5c1c983a5253a17f422089108687242405389790a5a240443887810a8615241a183cb0a0a4b9449c862711050d0e48480a712f214b4480887511620d0c6ca92a88687242405389790a5a240443a88b1277a1e042ba85690ce2141435783431ffa2484136826918f210dc6bf43438a0a09941a145059b2a029a1a1c401080a10fc88782ff121214141a1813f09fa2f82282c0a70f0224244bc852d120221d445893bd0d5e) (q (ReplayFast.packedGroup 6 0x2fa48ec8bb5170209ac2dc823d029627fc01280690f4a3b5c8af83010f561f141218a0917d215342a580e50932042406581ab0af614fc3988c4717fa2e7427e40cb81ca0ff40a58b8104d627fc012822d090228245f4875b03f6152c03487a50f561ebc76b87930f8a2064449915f0c8e032c0848d490b8e0c1c19981ab03121aac29f8ebd0e6a0fbc5174b71892216e411e8b99147628245f4845b16e128ee5c091d91476128c5b94a3b8afe00b40fd820902f212042dc854d13fe09ac51d8b7909fa1a847c388910f5a01a40a584a318012de62518c3a8923124413d823d15562de425c8bf696f347645ef4aab95562f4a5bac2b1171e1db62b28f5c892312447b18bd289232ef42488fe3006e44e43ad87630e761db25aec2b11ebd1db65048be90a9635dc29f44918eda08f424884a316e6476425c8b7889231244504845117d112465d4876d047a2fb45ba8a0917d207ec10184a3092247648d19363170a076c607826b0366291a248c76d17da27fc11e802d07ee12448ed84b9045a30e45ae90db010640525decb751eae33e45048be903f6080c0ed858f0a9614fc30a823a97533d8c3b68bbd04792e5600a8a7896df15b433b476d8b1608fc005800f1ec62dd45048be90eda082c60582db172a306c5b78735251e2ea25b7cc1b086a08240fd876902f60b845b7836498371b3c36c854d0a96122c1704b958b1608fc01b811916ea28245f4876304121d6c0fd82030a96076c7608b9502f60da436792df0a7d2e563ad81fb1d822dd46058f63041215343b4854b0db20d8419591d5172a2f4c5efc4a317bd302e0fd820b0b1608fc0058f6316ea1db43ad83e70e864ee47608c0b0db23f62605c20903f605ec1b486cf17ee2e5425c8bd297cb19549d84a3b97da137c4ff8481041215340fd8b9502f6254c51d94288a8315044194be18bb204625decbd3095e2f925d4ca0917d208240fd91a302f628245f482090ed21cd4367867306ca15b48214aab9412116c5f44aa995522aaa5d2c00b04bd2e765048be90b261da410483290eda1d8c101865527620be417b8735001e0e3c120823f0526004413f842708012e5e60580a68a472c4c58a85231635248e2c58275030516ae2d5892293d308243ad81fb0ed2315c4f485d904fa0ca40c08f291ef52e362d4841a967f082c10481fb04062cfa5bad07117312dbe8fd832a96c7020c3c94b3f98062dd40a58b9e966f17442bb4b1d8a9a28f43678b1d172e05445b54b1d829a053c5b74a09963a10ac58e8a090926127c1b3842908be2e1a58ecc3514132c748ec8a09166e307425a84a7173a30ec5c68113180205c45b9843517da4d8c473c8e721b52cde58e91d9166e10ac22f836717092cde5de8b1d8eb61d8c28f8b37163a1ce259bca090a960ba459b85210a4e29fa59bc54b05d229f42968a7a963b2cfc58e91df166e12dc5ca4b37974a12d459b4b3f893a126c59bc45d184d2c7662184b308ba3072504c54b141214b45aa4a098a3e080c0fd8a0903ba027459f8b1d166e2cf41de8b14966f27941c98b1f22662ce258ec54b0a42278c290854b163a147c10181fb1412077404e8b3f072603245b18521167e152c59b83bd16252d8e3c4905296bb15342a580e101ca122c6214b5180de007a504cb51054a28225aac52716612d465a88b3f16aa0efc55f4b5596aa149c5a88b3c96ab2d545a8cb3f0a9614b42908b37077e2af259fcb3f16a214b4290854b166d2d4659f8b5d16a2149c5aa4b5d8a3e07ec10181df23be078405e845f183a12cc83f8c4296ab152c5984b518a9a152c5ae847b16c52cfe28f81fb040607843b1875b08ca1cfa514c6830efe38f2504d0370b162e62503c123225127fe0218045175127f62768fda93730d5434a93a30dc616ac823825f02fe3abc79b49b7945227f41cc89fe8d1b1a3493d49b58c1a184449949b3936613b42778a089367281c2788aaa936313c42778b54935f43e40778eb5274604524d6c595206d25e64bc813709ad26ae3738390935302a487949a7a6d20caa4d2c6fb1699268e3d8916293431a4c36f499f8f32457c4c9c2ff1325266e34f83629333354c74f8d3c932f088406d49958f0a18e24c9c5c722a601a24c8cf332765263e0318c64931b23e40bd498b8b1219e24c4c0551899261e2e985cd0aed261605490528bf324f40ee4099813217e414f4981844a31dc0ed497f84424c524bec0b7016604ea4bdc2211f9125e626a90390d2e0be24b6c059003d259e3b387590db925861df81e292b700ec8a345cba472168a2e4c5cb0ab217224aac2af278d254e012919e929b16b49c4494b9dca4702338c67106850046008944c928f0044a3249458022433a4a1c0112855250600893fa8dff004437f41a58022069249fc01127e524f60088fbe927700449cc493980224e72499c011275124c60089382925f0044833492780224c22490c011262d246e00890329233004497849178022313a48ac0112179244e008912e84df0044137491180223c52485c0111f052426008909a920f004480248d38022234a482c0111e99079600881e49203004479748ff80223ba247dc0111d8923e60088ec28277004409d401f8022007a2bbc0110aed1df62e1939488e31df423848c5842e23123e6c4ef0f991c0e3be870287ff12a41ff48f38c423672474c3db1335) (ReplayFast.packedGroup 6 0x2e6412f4f89848a2aca7c3c90921253e0e19e80a69ed30e945294f578ec21cfa5b8c21116e13d3679c8c048fb71f6c1e446ab84b61aaa601c20118053d069a5934c9e5f29741d18a6a9e570e6c52e4f1b872a0e8452d4f15819a45ba783c2f9223927fe4ff93bf0aed3c0e78180a69e0b3e7428e4f0386820cf450b4487890e3bba528c0110e7529265288a490666292a53ec52114f9015602a813308352e9611d82390ac62e92633c56318cd2ab65569325153d26264c480a7067a50c277ec51f211d3bd66648dc5055a36d274ece9d266a3e22778c7f11ef528064db8a009dd3016449e4ee797720aa45f84ee599ae0ab470a4ecf9b0a33341558de69d8b15fc2bd8de69d8736046e282ab1991272610c89c89d271a7482d4e8d814e272c5decbbd152d261e04a92328e0b1c1438089868d6f1dfc35b4d53a51a28421c8c3910e02354a744c58b206d3a163b387590dbd3a0e2c58f669cdf1c0438289409ccf30642ed4e5f92661b6a72bc5eb0c2d394e80186dd0d2a098a723c707248518963c78aaa86370c6c3124e3d85360a740068565048138962108d6d286e1fca5acc0a914cd2aa63c78b58954f00640694321954e2aa218dc321063609fa710c69d07cd098602782609c3f1e2c47f4c6b847208ec0058c6a92f33c444bc4deb808a16747ca4d9f896a2dca4b9cb7309723f4a34dc9730d3615da6ceca1f1b2b0ce457b4d7f93ba26f419889d8968f15c4150423d847a13bc2728b469af708844bf874b1f792d26290852d169135de10e89be9ab300444b34d5585e60e446a9c7050aed35467c7846e9a9f0f644a68f3e99db1e2c4d24cc1894612e467640f581ea3e7265fccbd1982128465f4d4b9a9612d425b8e2e9a9738b425c8e4a9a9312cc694469d8d3a1a642bb4d43834a146a2fac5f507cd34ee35f86cb07cd30ae61582d681fb03f446646d78e4a1cb41f346c58d8a1b5c1f34d278122034a67dc22503b52e465c88e24999724cc36e4c9d82c205b4106496f87d60fb40fb896e84971a9c2be824a98f309d408c4c738b1e4782635c56304c1314e2d98f2a989f13ec3704c4d988e185a5c8cb911ccd30e63c5873a970707fc0fb81de8ed31d7c3aa86dc8eb7009c2bf90db0b3a2e0c53b877f1871014e04790bf011e1d6c0e680530ed1312e0778624988f24cc2ed4c438f1a50fa620c727121130ee4848576987315fc8d64c378296152261ac93d041930a6077801e984f1644a0d4c1f937a04144e24c1d91f23c1a60dc0a725962842607cab3156e302e19980a68a2b1bfc28a4c038eca146a600c3f907fa37aa04bc09701261eaa312c62505f12ffe2fa844c97fb1bfc28d4bf79e7a40d48ea4bed8346007a5f4c1a317bf067c00f4bd38dbe1a3c17c4bcf8d424894276852d1d252ef654892c915092ed61eb813104192ea61a990b2937348ec78d93928ba70d5434a84fb0f16517c36f85cd0ba6176400885db0c5226e25cfc1eb0f992e761c18f3c86cf14cc1b34b9980a6013c1064b97856247f25c8cd31193a395c5c887af107a2e5c7318b9908b6394a5ccd0db19392e5e64e8b910f5e20f486d8e53085212ac72f4b9184da2f025c3c57d1d9d2e1637d85370e7d2e064498b79838a083209bc4d91dfe04dc08a4b7396e62de46a884b31a712de624d849d1a852dce9988d5896e313c482b4b6b812a08325acc69524e91ad62e183410d692cfe377839f21a52c761ae817e95571a4c27a86e293132a1405383331511032e0658988929b032c4a645438196150a2f5c0cb0bd528ee06594728d83032c36041678196059a516c0cb25b1287606593e89437032c9a34a0981964cca4ffc0cb277524c60658c369223032c498476f81961dba32bc0cb0cad242606593b4920b032c5ac48ff81964f02449c0cb213d1eae0658efc8eef032c8094625819618923b9c0cb22051da6065891081eb032c07a47638196242232cc0cb0cb1012e065804a85a7032c169475b81963c12355c0cb1f55176e06589048a9b032c77a454b819623fa248c0cb1dcd0f9e0658772841b032c10643678eee4a4a175c22518e205f211eca2f09c228b2065c23d1556032c175843907ce30ec2518a0917d20d9c2318b8687cf08f41758aab23b2477c62584b9173d0bae21b80ca847b032c21c8aab080e2f3c11e4277809a09dc1f3420b89de2ca2104c64d05d5080e0c6946883f713b42718b288313159c2ed40cb892208240fd80cb1732062421a818083131d6c0fd849101962e642c58039047e3ca43b4820912460ca42a685d909fa3dec0c440cb841610d40fd8209092205e406587630eb6153410187690a961b7c0538a3d18962e7c59f8667143a287c50d87ab144a12e40f38c3b183e28548fd93c7076a0e32105c0cb09221d6c3b48bed0dba2e445cb41898196124410582090eb615340fd82030ed21b7c0c08a3d1805032e0c480cb17da124410582090a9a07ec10188930302300c51e86ab163a27a62ec8c569127032c21a8bec8313032c5f684350312032c5f691d9092208240fd818118761eac4f48b3e8f5715342a58a1d08f6286a0c4c491041207ec26f818103120544355c54d0903287c1f7c4e11435062624884df01962fb44f491d916e612645b540cb892216e411e8b99147628245f480cb08b62ffa065c1fb041212442dc8b9902f208f451d8b711412)))) (q (q (ReplayFast.packedGroup 6 0x2cf21c5c38b0712196c92c53318c42405a791c5c30c6929fe2e18f2294f7067428b452794fe149c53d46338b8618ca993c75f0ece1a6a98bc1e1033209ba98ac67b05f204b40bd53138cbe473479e531195262a444e58a830faf18843eb52bb8cbe3d0c79e4b8989124aec5c453098c2a19d285ec9fb148e299c52a8a59217a271297fcb3d14ca0e7c58352f78ebe1d9c3b5869a9cdb12747364e5f8c2a184c3078e5ea5e725342bb52f194ce2d041cf8b08a5df095c977528fa51e2a02977c13112223e9a972c26f1f4d4b0e5438a47072e2a22660ccc115113f0e961898099834c945484cbf8dfe1472538c1d91fa129b69ff80a6949332fc6608fc319cd0cf65248a6d067a0cbc53849a9844226a2774c08b193931b677481e0888f111c6368576a397029c58a833315ed3cee3c091cb0f021aba32cc659146a3cea96fc09119392b365668ad706662b2a96cc9010e754b2e065820d0122007a964c69d20914b0e05b80b3256723e47d352a58a5e2e6a5b5c09116d53cee32c8f3aa447003c91152a1817202d447c50bf82c21dbc85f4ee99d563ba2909c863057d3fa69928fe8a1ff00540698a72822304440ef501d874643fa6a5c77b203a10fa6a4cd191a020aac65d494b9296484a695d2ff13b934966a58d251a9234aa840d08103c549d62b38240a4a3029c58a833f143d44f63af85b69383084c4e049bb8442085c4dd4f7d816e02cc4974e419a5e28aa715ce411c552e2632b8488946b0a4c2bb4a2ba4a244f20fdc1fb014d25b604d892112d9280605384ed171126de4db8a01146a0e5c51541a9802a06a200dcf7d24ea006a7cac5ed1f291f46099869b0fa21d9c9f3935aa53f41fc370405580aa10ea94ec45312413a8685f80191d414a4e0fc820703010c8619089891b7d3f560fb8fd4a52309b4772528f9f062ada946cc8904ce359200dcdbf0036344a8e4d1c90fd93cee79d8576a5133aec21d41a9802606a45cc52838d3a0c9293dcde71b920ab4666527582a2053c6324e4d8afe160c7265239940e48e291bc06304321f022d9d237014e422c2d944f189e2029a935c59f14ed49469288a17065e284a928c33b066a2bc2923ca0b00c6275291bd08b246d490e30f8b1ea4733aec923938ca46f046437045b3823222fa26bc7f31d76135426b85b3248d3a7e31090109d2b1e3c6084b65a5ee2d9253ec2e90a5a29f272ccb0707322cf212cc69504b1266674f8999095639624ccce9f1d2a2662919c7bf062109664858258a0af15c482b4a0789ea40e21c2c4f52719096612c85da86330c641c2820c83a707f450341cb83a6072c10641a5834a14726aac6e10d26219ca2f8c26833f067c6aa520b8dfe1462860c76b0eba1b6a6cfc0a72182029c5428339140524c617d92bb1261109e09d84d9084e1372539c0f314e52dce3b5875d0dc525ce4b98b73096e367a903c76b0eba1b72462ca87118a2a42860c341218147ee2c685eb0e3e185a12cc2590801478645f8bfaa3bf124408a51db8e421bec5ff846ea3b313bc9354d119a16126c68851d5956e282c19d8a8087bb0f7489d91bd886e10b499d51ad885a510c99d49ff8b1a27fa8d2c4af092a34424b7c2af12dd467e3c586dca2ef1ccc9e5516f8312424a8b3c03322cd143ea12850f0032516a8b3cfb1204f409c2c986e0a28312bc6834e5f9cbe44be33c85f5a57624222f8c5f10be916861dc85a0a22f445c9ba42f185e20caa894cbff18aa23fa88bc50f1ea9414e829802d005632ea462ca97118a291a881ca1d246e0b4a781cf0314062a24879c33f014d43c6391909a874f0e9c1d08b1aa1a71e3c7e2420b89ca082a2b7c3f10add433e2fb85f31a75433645f80a6a1830cdc50949ffa83e185a3e8c7d113fd332e3c58cca9c430f5c71050bd8432501a84fc53b03c5426e3af87550db5425e6ec8d090972372283dcdd1055a334a0c4c56d031141e60ff87429d17126c74550759b8e341c25c8db6a0db36dc68384a31b79419e9c590671bc212cc7035067895a12a46f144b1a822110c2588e12a0b307e40ed50578ace185a45fc8bf264e370c3528dc6a0ab242c16d5053999a00a468550478ebe1d842db50458d3a24ba821c7a70b6a4942819c88b1dba45da5e1d163015e020c6c44a0783ea076a029cbc300a5174e1eb85d2930b13a450344418742261210ac21508812446112891089c7086c2714f1b9e364a0a4a1c565128524e649d8938975f00e45d746418c822f2a812c2b1258531ce1598c7293fb1e044fe4737a3a21cda440c12f1101406e1c18567055e159497982a08d5701dc038801e8bdb090c35545458bda4e32220c545088118ce3bf8632a02b066c9b05013845e4f42271c4e3273d40063bf9000a00b4b3c5494c5185563142801c26d27993ffe11293868fcf09ac3f34ffd967a2c541d28a649fef2c547f8ca1f06762a427f7cb4f0ef62d4a739c8fb064d2ebe5d7921c9b3f127c6cf8e729fd72c547f4ca1f06622bda539c0f70419190612d826716d9068e00c81a30c8129b6539833714d93f9e09990d50ed627fa5adcb1516b62c1a7ebc35907893f4e202836080f701ec57f4fcb8276136204ac09505453b6e3418eda92e73f4c4b98feb16e53f263bd901d0aa93efe349945e9f6f4a1c053469b8d360f9a7b4cac51ed22ada462c39f11893eae22c85189f2b) (ReplayFast.packedGroup 6 0x8744dd40f785f20bdc07b8f929e373c6c57f8f2b156d46a61a89356a25b487433d8131147543b61269256a18315b434c8138a17b43b412b8767125d3d1e7a380a6a08f01d45a850079e0644947bd4fe780f2474a671cdc11b8e12cc6db4cab814e338c8e593030ce208841998caa99c719c44618ce3043e27927edc22113b9271e11089c699572b6474f8af89947328c655405580aa06027c2c03911252d2e5a587f09e8f2b7419f8a109607297419f89fa94e72c5c19f8a208dd729cc17a456f8f0e0f8c375882903de15ba25bc46701e912c61358cf4888712c42218e0d096e381a520cb0314822c42338caff16262bc43388b109693475c0ce8b489cbf4bdc7558058922b117407a4697849e245209bc697026d37d66c58dd11bea36ac2398dfc99fb0f5c860836097ef003c8d4856d23612cb682385768d5709e41ee40f581ea184c90c407780ee1aac57ac28d264d28ce6f289b39a2e12e470b48c59436076a3fcca43118a28ca36ac68515e906a60d4825e8b53234c17993268b4f044c99842f19e8e321216cc2d50ff20b5a07ac46505e210d407a418983ea137207ac2f10b4e0f4c4d980f5182a1b541a78fc505660aec7d88ec1001607dc16c82d50226118472f40f585e2169c30a89b30b0e2cb47c292ab031216a4633846105660b5c7d8800f25ba03d481c8f9d07e903d663383d306ca08a467e80f507e9169e17884350b4d2ef627e92a706c5169e17885a70d9e41c499d45a7936618541788d7105e226cc30a8f850b52114c9fc858708c2169c9558b2d0f222ef47f389a717ee0fd25dec369136709ec17848dd892a3812273c4e71655231646c901685e30aec17846b193662312178c46505e118ce3a68ffa85e30bc446e94230d622ef426f8632977b11848f18ffe8c670bc446e86b10c2a401c3ba9423069a4f6c2fe832d0c662ef47ed817308c24daa7edd289266d2ef65de80a68c67272c4f280a713d614b42a7863313cd1ac617888dd1fb64f6c30a85fd014e0cb49ed834d28462cf45488af716721a1491286b09fb70bc446e822928460d349ed832d1fb6137c8f1912d03f53f6e803877528464f6c30a85fd1fb642f49848221014e48fc57c53098442155c0538633118942f611085570c2a17f405388c50c662d027edcfdb014d397e06f89fb138a291c03190bc91bb0bc4999878f1d8207dc1ac88dd26120f4c2308e5f0da24dd272fc43b1cbe3aec15982d4918b23149884fdb9396279c3198fda918b41a44624fdb938a3f6c4f2526394b227ec9318a6491e315fc4785333a612118430a93318cea4dd2993c8cd05a94c76113893ea62f14b4709530988c20bc41e980390226089c75591dea5ef4c5c7ff52598f021aca553cf3711262a9c08b521f990637546ae826b083142be85790daa1eb07847c880949cf7377c6f4849d1bc52ff69b78b95893e4dca178c2b305e12616467903b1309266e05980b7044a09bc4c642f188ca0bc24c2ca17130a2c42178c99b05e21b449844b499f4a475c2b68bfc93370aec4cd4a7b807225c48ab497380f60e2c4b9499b933628c623093749337163c17884df065a03fc8618173030600e44b88265022a455c07680ef01e20e2434786a106a6185420c8e510bfa118422981e114f6083c6718add16923a7c518468f933613f220ccdd5190637249358d5c85e30bc415d84190c2a43d4a0591a10cea519c34786510d962e5432d87171cf52e5601c8115026e2e5287ad33b083200e408a80f108c20fd238bc71717990bc615d84190c2a487c178865b88c2078a178d21f0b1e0bc4a0591a128ce195432d823304e203f616a81ff040a03f232dc35f047e1fcc0058a7885e30aec90f858f05e2426c202874303fe0e3c32d42f186d20d8c119827121ea0bc290fc58f007225c416b82d522ae1d9c315820501a2519c26c8a789d231b941314d2d8926377a20cc61508323db415d8cfb1d220d7433a8d2d00f60e2c1704e918b1e08fc005933b1d2219d232dc07b1a59106630a858f057600e48f1827106ba19d48ab865b021619d4230841907e9196e33a811701da03bc1c4807b08c2196a8abc2d711a60b543b38761119a03bc98e4e91a816519ca1a8a789d1f2d1408a88fb01de0caa178c8d305aa081417888cc9cf739ec21d471787a60f5403d46b18efe170c38b86b080f723a403d91569d17188444246578cae0f9a73dc5eb26360f9a672c221294d06463ac819099c740ec59c933115c514363ab850c997b339465e849f19c5269e4d383609cef39442708b1116060e645974d9984323662738d2f709b1393e0af820c87df13bc1f741d183a20724106469f8d3e2d2e98987f2968b0034a2b46578bda18b209dc09b0275106621d8eab0c2a1e4432b8419003e24f4229809a8cb7393c32d465da1ba19ec32e91008caf078c8eb8fa5033a15b42b381e117fa07e4796865694632d2c518928b168939b637d94768caf195c7d243ff9d2239b21fac3f507fd39b6738849d1cfd328e9a48c9f093a328a730cefb1d350fd61fa8e61096639b2730c3f51d1639da72ac521243d393e72784a709523952727ce610966393a73ac13309b239963ab93269cbb28545128399142d394672c8b148717473432f838a87ff39d41ff8e7b092a3a3a32dce5d1cca12b472845338a6614bc296861514d514ce53285330c2a)) (q (ReplayFast.packedGroup 6 0x383e2fb829e945b3ac47c88a2c9333266458a47259aee40d218ec72d0e4a0c726fac74b255135de2d68f2c9ac71a4c60b4d4f94ca041450f4d2988c61d0267cc38d0ebe426c8fc4ce3804600a46324cbf8b0215ec70b4bff934a2ffc39c44e9997e13a24c5c1c71c9d17d66b8898b0d8e17d265fc7590ec21cea655c0f122b131cea2986e098cf262c390854c98833f7435b4c0b84e20ac416a44b19a2e12c46324bed81064f225efd3fd0fe12ef60079274972b2a247e08a9096df3c6c55f8a531fe62ada596ce2d092e34a2248c161092232745f68a2c9487158c5b747078e0e290a581c6fb24c9290e85b91269463062455f8a311f822ada517ce99145e39fc2c08e7c945f15ec2be8e80943b1d7485044e789ce029a4e0cc0b15f101560bf8fb50306158c02a418983123da24ccc3a114c926163af875523f525e658b88c31671251e571937b163d23661c6942d16591c2e317870a90bf236442f458f91b2163c10c89ee91e34d0c6f347f9842227023ebc00b25d91ac601b823e8d3709ac70b458f91b2217c51744e98e7644f496c43a7a07225e206fc0df04f213a20c4c3a71e5d037e2c7858d128e062434d86770ca61cc427485fd065a037c1a583510ff23784703849b1bf91a6e398871f0e4e163427485d90d7e19b421d93910d61037e0c489470b1e13a407a846501be0d8c34d91cf281d1a6e27481890b1e163433b864f0ca6251c23280df06c63bfc620827b01ea4b4497640df8b1a19dc32985710e621c9c39985fd06ae203c760811303ea037c7388a3d0fad0c76306869a8313251c2c787310e4e1ccc2c684e904ca10d421086d10cee193c329846503120c7409f817320a64dbc9b88b9518ca342c686804511e10c765de84fd06c60c7426e418986ae3b040c484fc928f03d482b91a10b1f118407a858e90bf08846bb46b18bd64bca32dc4b309363812307c9dd173627922a2cd4f05b514ce0bb83dc8a2b09ac6b144e981ea40fa1c7cb2f09d22cf21c3c96722321e3c0fb87431ca50aee24f8e2881eb0aec07a413b82764e3207ac61501e90ace00889331439097e2f6826281eb03d448a825f0a2a01e41c3867509f64a5c7ea82b30e850e1e03c86b10cea13ec2ec84031eee3d94159838f240633fc8be83868a2b117412f89470bb2245428a912501ea163415982bd0466183c29980ff0226045400a80eb01da151432d82d70a12513a32dd40b28ce46847b586510bb224941ec85fd04e629e423084df0a86078430c820f10be394432d901128b1196e4c28e508a6724544a38925056603d48d08f6b057a196c03d84610a65145622e8514928f19d407a451581ea1454a33825f122a163415282b30072507c33a91a1281647d45a28115124a3dac43d801501d6098c2a2894708c2217c2298e771be9251e28486748a2b11744a380f52342195412f86750bb2507c2c681e52816245415982bd0a2a34bc5a58c4504e629e228ad1a11ed619d449294670a2a11844cc494781ea19d436484df122a507c2c681e523422494a0582b3057a3dac28a83d70a95145632d807b1b6a34247f48c2e84bf245415980f5227616340c186b104be4a248d08f6b28ce0af4a05845308c2145452146b1a3e605fa12fc0f50b1a08fc0058f63030644ec48a85fd2816097c4a386530caa43043588a2b20d91ac649294051ae2367c9a886b094874dac06f807b0a4e374a51ccf4d10e11c5e7ed8b148c27319c8b98cbe81eb185407a43ff8712469c5ef42f39606029a07ac45d07fe1c5c2d380f505e6184c0c18fe702fd1c5e1ff85a705e610dc639846101ea44ac30981831f8646c2271cdff0942384a179c45d07fe169c48a807905e605fc15e823308c232ac08b80f107e90bce1ff82bd08c2169c27b84df056608cca11891500f217f4210843504fe28e438b8a4304a2251c8d8811705e601ec29943ff922a18541ff84e30dc2328e215933a89c7328c1ff8461124a13ec21482b319f2138a651cb5507fe389c230892508520acc15e84e383c6138c29943ffa3c62d5427d81130bb2259c13284610d4210a421b850904660acc15e8115228e3ac4755801501de4fd43a182630b2e328c73d8a7707fd32ae112810d1d62483c037818097632a1c54b839915112d562ec86e092e739545aa8b3c89c7044c4b94487867e138a0d0c1a1090d232e1d788ca94530ec48d742858e960a12186c3cd06191ef63c287bc86371d5c18d45478a8e28a25c0c2131fc129f601a8b808a8b13d42a24a518f162942521ca372846474a51cc07904fe08cca11822521c60784907819d1102094c6558ce31caa472a1ffc3ff1c1d149e53e8526946f05b455345a788ba169c230906693632ec413f458f8b1e40dc9ba47f994861fe430f89b1147213b451b51df9d56477c0f14b499692159c7d2405988460162944c3ed28ba0faa09dc1fd040a04ea7bfc08122c63dfc14347d794ca299c3eb8a5ea41f24f40f051d781522992518cac514a614c455f45a78b4e473c22e8a308faf26eca5345a788ba169c07a87d7054a36dc6e382bd056616146648d8100560204204883d0f6e401e90780ae8faf169c07a87d723ae401a3ebc5a701ea137c2fe87d723af3e340894e2f9d5238ba3ebc0a724a24c1c7a387d714e5169e30a846126d6169a8e9c615236325cc299c5331ba53cae1ab88149377) (q (ReplayFast.packedGroup 6 0x1232088c22500ea01bc0b181cb0bf102360968111011a0e8c71384fb0d960efca218f6322724ec4a0793e50fae242247cc8f9096a12bc70348f99a26129c68a43a3811a089427d8fcd017a0e761128cfb2212411c7b64395873a0e52046ce27211500be11281df03c63db40468197005e2d421cacb1b158a0e54586439d8e1246641ce83a315fd04b627d817f1c4e409c088c4fb025a10ac27d843902224f949f1940f044a4a84638853914120b82088c4fb0872412a024c111009213ec65185f58222012427d812d8d9e10e40bf4111844a012427d811102fa04b413bc225076651ac7e680b711f104b627d804902221b8490b817e822304b408883b324890446112804903360442096c4fb009209dc9f1812d20960d6c1ae82252122066c635823b1ebe422c2b38cfb213610141db8f0705b6422213bd3e3025e08944cd946a809301241ae884304ee13ec024819b076617d487d838d0e024ec484d47ab9e12020c8b245f586aa0d740b78225262a159c0c142778092022e08685de8093043408584fb03360f5411280490122004c71887ab1fba025c04585f5274633fc34a82ef04ee31cc37085910b1a11ba2fac3d5033638c43d58049044a13ec085810d0122022c75583b31196025c0098fdd176a2cd46338433189a479c73785f4989b0f540d1911d0ada15c42b386551d0a31342374e31976a08941ea819b09f6042c08680911d5e19741d985b30bb2319e3708f771ede068a5dac22507aa066c27d810b021a024414893c5253d02463b18926809313ec0cd81d9176a1974633838d1d6a1b8402481d703b20434085819b07aa08944668297118a249a024c1d90cba043411280490ee623e414893c480933f54048804898cf0f543b08f7723ce1c04633465d833619741c44bb5821a042c27d819b07aa08949d18eaf176a2e644668d2704ee3ddc8804bd39d6a2f4a6cdcbe91f25365e39a919e99bf1e3c1a78d9a916741444594c5b8cca4a8a31dc123042214a47c481050c75135673284d49697118415f489b82da42fa436c695233d1dd608592228bbf09ec7d8453581023b443d98899236602bc1cf919a89b31bbc1cf904088270f9c2a1908d03c9045630a8413022a3712209c413022a32646db4413817a045477686151c9a13649b683bf054a1c240d5889b19be00ac29d8e3b1fce365c29e81e3230e20cc41e8839106e1e543db886d113202bc000860b000615742ef92051dda392426f83bf0e1206ac27f8d791e4a4f7c29a91490eea43942098e32913718541df82bf022a3bb430a8e4d09b20a9438481ab1696182c44d883b21b638c429d843718b538c65a5853d26da04541df81e31c6e44fc7189205093638d271bc2a50e1235e48a3802124112d2e2f1811526da0efc29e81e31c62126c5a5902f227e38d2718c115077e078c71c8b4ba40a2d2c6bc4e1ba40a11ba26cc11509b236fa66ed08d0cee07943298fca89b302f430a8eed077e14f45738eb103c6517c51e84d9169700e48a3453b81063bac561901e822b14ac30a8eed077e04547bd878b201e1854295811514563dec5a583bf193214ec37e8721017a484c237453b8a56045429d8f7a969719b4337878b077e244c05e8eab057e1c8414782b292c31be483541158a7a14ac4b08f03022a13f492b82550fe218541df8741211a19542c9857692c33bb41df878b0d2a1b74337853b0e4224045a5825518ae25825a5c6951efa3ac415a49618d62258229dc78b0c2a0efc87e41159dda518405e853b0fe633742958f0319323bb482c811523ea04d412a8273231229e229dc52b1e0608cc29586151e06451c11a8b4b0a761224245801910f514ee29d8f1f27be19da5a5c3bf16961fc4158909f0cbd337629582331e05326630a80bd177e4162636c90b25e92efe9b6803b077e02f429e8eab21ce3ac450e8ae70b224c34776844f085a10a420e84db18ae31b408a91df01c2089c892832728be3dec33b8a3d1c8a390c7188e37193218f470d8cdd0af6178c1fc859d008a020c0118bbea24b09c42db832b0bb60d8a636ceb1044a06041388c6ca1cf195489691f4a183282411284fca16f1e2c2e785d525b13bb69b680bd077e14f47588eab12c218547608ae720160afc2ec827504f60b6c1948eb521f64234776458f81b6265c2c750098eae4022850cb1515fe1c5c5898c09162141661df8e54a073080482c44578bca115a805c3bf017a4db462b8e549ddb43d41518225168930ee5218593187539ee6108e7a92330d8c48c836892831ce480586f90dee250273dc98703b9196e89f8eed0dee1ce2271ce7b0cb6138a7f4c0bd1fd1402e3b487389fe7020c4464fe9885211ba7f3d1631586466a748c43b1c4a3a427f0c06d04dd3f760ae8910862f159c2b183169fb73c4489390e69f1306348054f6b84da01142bf850487bf20b41ef4f69867640ea7abc33b07c52d1e5aa85b285eb0bd417b8019168d3d365588f8915010a262f282889c8339047814f2fa64623ca78dcf7b17953b063ac8f5698870eec6214e819d92036273fc667255e49c273ec06d1ec9014e16680529ce323e47384e77821a042c00f893d25bd12460b0810d021608947388013012224442484e7185420a7c4668a3a9cab14f40f140498092034a729c45d01bd314e5cc8c529c9f14f43a046618eae198242fc85f0b1d) (ReplayFast.packedGroup 6 0x1460288e2f1c9501460288e3f094238b2028cea9093a38a2025c0b3278e012c81281d7206e1594a1c80531ebe014422b907f1d1209e40758491006a0c7a075c1cd03aa0714610808f08ae00d40d480ef01d61dd44818cf883532334738801f128a35bc06584051231014602580b3206e159481281d7278e41fc02882bd016640dc2b2804b2872014c7af84371f5d01460e681c5011e115c01a877509220242025c04b016641fc0d481d7278e00d40288173063f451c271405180a2012c0d481cd038a02cc81b8f5f08ae3ebc5cc831f1dd209ba18fc0b320fe4f1c0d48035228e075c2714051886e012e0d481cd03aa071402880b31d123d7c83f8457006a0c7c13c827300963e343708dbf016a3f843b18c29026a3dea18fc1a9016a02cc0e681c51d124f1c22b831f04de032c21d431f816606a483f81d7278e0af601a914707e906a60598ea080a302cc01a80512446045a028c4df01663a247af916920fe075c0ea874100a206a45008265278e1a84370827104f20d641ca84188353075401a91f51d59014605a81cd09be02cc7448f5f278e115c13792a11fc229f4028843a816706a415c80b328462da2059c0b316d103462538d2d1bc102ce05e8457016605ac0688035154d09866ae8c8300860c7a068c1a9016609e41389071046a0ac415e82b9006a302c53d88d305ae48c406886530ada09840eb8469218627dc3ed8a7884c33b0433a835d16d107a6419883d106a3b5c3d7899e816702f408980bd03d202cc0d4823505620af415c82a508ae00d421387091742045c79b801901e2147423983ff146e09821ffc3ff080609d48be869e87ff375c6c185e51906290c33b82630c9e09fc95f83ff085e48d46e4447390f633fc33b43ff9ba228240fd426188be147401a81a9017a045c00c82b905622e841ff92f9046a07a407887db01da02cc1528b970b72248c2ec85d1026a09845ad8035022e03c45d0845508c611cc75b85210a5e4c0c5ab940314ad129e24d84a71bf9147603c81a888e736b46c68df708e637fa213c0bd03d202cc0d480350cea2e8479b940b19fe098c03c8402863f320c6eb8dc905b3160c28241e9817a00d415c81e91bb2027408b80f11b9e128424e8f4f08d2374a0f4c03517660ac415c83ff03d1091e0eb874083d32a7415e82b91a5102ce15882c1035208d413282b9054a00d405991571286234c4d782d7264e48c432981e50ada00540768261089a07a46da8da31b0637346ae888b06021fdc3f491c1048e372c02192fb084e320a0f4c0b3056206a411a803511a615b42d482bd057207a416c8a9c83d300d48ab831f05ad02ce0d482b1046a0af415c827504e62da41288265006a02cc08b8ba101e2067c0f486a1286a35b460082d900f6368c6eb8d831baa373c6e582310bca15ec326859d217246aa16cc45712022d4452884590c5225820f4c0b3006a045c076825101e209845d0819f049e42cc152851d03d23f5416c874283d342cc01a8ba10a3a1c2408b80f1003204fc132816d03d21a7c97c863d1b6236bc63f8da70af60114282845f1b4918f660082310c7a2abc55189d111652a8e6e18aa31b1d2abe6e28d9115470db4053914b15dd22ce2bd88b293a316ec053463d8c7a190c32686771c0922ce7858fa10bba178c2268d888d3f30046d18dd71b0637546e78dcb046217942bd8b7e8a3b01ec33a8db51bb248942fc431f8cea0b662318ec084c31bfc7d5851c83d301e496a8d6d171a09fa059c457038a0734059826f019622020d4cb6908ae00d40d490710306465c0b9815f02d63d8c2b18a7d03d20984483804f063e03c477f8a7884c306a40f4845702d6057c53e81830ac63d8c0b9919720e20ac415c869f1e7e10ea0f4c457035205ac0af8a7d0306158c0b9907118ae0ac415c826103d20b647e982d683d306a40af803508ae05ac3b78b8b04de2a9a0d4cbb5006a3ec462b8c4f18ce0ae48958c5705620af422b809d194605b445981e90d62158c1ff8a9d0e8240240eb853720b64b0c0d489d0953b02f403d49d193124d421ffc5f5071107a601a83ff014e44ac4e8898903d2370c54385c3161127467ef905b25de402403d48b3990636d46ea8dd904da1a9c5578a9d13a244cc55143ff87fe03444594ca398ae4332633c17118ae30f48b390cc989b0d8c1b482711d1d2ed601a8bb3817a2e825cbc27f087616d47484b5195ce3b042ed4a0980f21764201917d1765266e3ab875f0ece104a3edd43519b911b65fa84a117b9115e3ed899b1956075c22b87650eba080422c846d0e76493a4cdc45f17a2115c5fa84b317cd1f6e22f8c2305721f6a22bcc5708ae09ec61e820703f2266c0c085d907ae0f4c78d499b886a115e4cd944320fe0af45cb920d18ae00d403c83d71d6a451c5e68bcb04b61d741eb876b07a63dec8a28beb178e2ee45f88bdd1d8a167c22b499b84b6090c83f8c5704fe099415e8b9707ae3ad411683d3006a2fac5e38bb917e2266c2cf857b0bca04fc8a3836317ba1a841fe864d2309266e83f8c5704ca0af412d8beb16da2fc4021857b08be14145e847ef89f626223edd15504020f4c0ea87da8de709ac3f7915e85cb1bcc17290b08faf4f7403d853903c517e60538afd06662c6a2fac3d503e607fc0cd8f848747095496441cb8072480c2c991f5174217d487c4163874e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f1a0a4c14917e90a0e04485b90276096c044859f17a215fc1eb83d316da010c1358a7722a614120dbc68524b105269039190827709e429994430d3d0226044813b17a2096c1ea81f904020f5c1ec8beb179a2ee44318bd902920d248aa829d05362fc45be857100320ab417e8bc705060c045e59071036d0a0e15683d507ae0f4c5638ac9072e0e6429d414987b20f544318bd9179a2f4412d82a50292115c5be802b01060a0c0d580af0f621edc404883f113a21bc1af8c07178e2f2c5f883010bc64f2476f93cf09fe2fd489f8bdc850705248388bcd0292096c5e5886f28322f1a0a4c28306be05241af8bcb1726081c0fc8b6d0c82052c0bc825b16da010c5e68bd107aa0f4c4db861505b22fc20a4c20703f20a0c0a4817d04fa0f72141c0bd207105265e68283029240945be428397962e4c1ec83d510c62f641eb83d3180e409413e8bf116fa0cf452b86cd17e9022604482a717d62fc407a8b9306be2f2c10383d503f20f647658b6d02f2052c14142a7811204ec437845704b60f541eb8beb179a2df45e38bf106be0a9c1b68bcb060203d45634089850204ec2fe808908ae0afc74e907f10de2f345fa8581178d06de0ed8a530293271c5c9408981120d7c5f540898bfa04ec10383d503f20f5c1e98beb17262f345e58c3d01122db40bc8bc7029628ac7bd916b216e3972044c2810bfa2f347738bd104b60f541eb836d0602038c56382e7096a0afc4058be71da211640448bd8827706dc5f5839304b605246118bc706be2f2c180813a82932f440a481b1a2e22e9c2364149978e2e4c1b081b104b6081c1eb835f179605241808a59142630f47d3435f84f60d7a1b0ce8316f906de5f5886f178e0e4c12d83d707a641c45e5830115e206dc4ec435f840e07e41eb83d320e230f41af83610db205ea11ec0e3021106de10f813b87ae0f641e98ad915e23cbc57c40fd8d4e09b48d540b1a78e116c09d86530162326407e90c31c1638442498e0281fb04ec22d8653093d02c609d86530ca2116c7b1867506ba02c40898e9b12e63842058d195027619d436580b108be194c32786550ae215b422d81b70b2a2dec01e93c7047a0abc07e8bf10a9508f60f18e0b00f638442558d30816302c47b1413b8b2a2f5c33c845b278e107c98085951ec600f433b845f089e10741ae86cb10be1cfc1c982af17e204ec7058d3b047a34cc30c934e883f1d845bd8a9d0ebe1654a138901083a16da0dbc45b08be3d8c0db841f06ae232c089441f836e107c86185e8883f117c9e3855b055e06dc145829105262dec54e819b1d563ac451d85e90b2a4f1c8fb80ef25d6107c38088d88bd34f1c2ad82af036e117c2ca8b7b1ec600f454e85e906ba044c0cd8eb123ea405467c45e9a78e156c15781b70bd20a4c2ca87910e261d7c3b3869d118a17d62fa838c8e2706dc2ad845f278e0a2c14982af07aa00f4626816b21ea2a9a2f4c03d278e2efc5d085f51df106de9e3855b055e0f542ca81b70dfa3b043a08d3b0d72127a0dbc45f278e156c15781b7184e127e68c8e03093e38420dbcd19036e078c6eb8e190e2638422add3c708be0afc1d9859506d64864152879b0922116c2ad8cb518fa317c65685e9089e329a2add3c708be0afc3cd83b507662dec1b582a51ec62a7470a8cd91b2235a42cf8023045e020442387fb11222b542ad811304ca05cc1ae8e0b0b8e1a9433a8e18908f124470183fd16f635a40218f6304ca1eb43ce80e11e1a3de22f4c5e91d723b74423479b953a385468c85952432323c6c893c708be0afc1da83ad16f60dac7b1826519b235a43cd8e03184e38644c98aa38852382a4c9c04312a61a94551479b96f635a4021859f010208bc0128f6304ca4f1c15283fd01ca1e6c3ce87931da21fb444887a515aa457c2ad8992958727ec523806313892abe35882be80cf010c352806715473e5c53d47138e2629aa54eca9d04f63d8c6f34a9d886a2a742578e0a953b41c468c4a7d895a379a26bc4d7208529ee1358b8694af0ab42f180831dbe2b0c9af408985520db40448288948709aca1d41b7948606dc0d98cf0948733840da8e62946f0ab46d14a09805200940168c5c93ef05346e849d18d4a359a4e3c1b31799160638885810bca466c44a87f51012190c8ce49af9a120aa4680499f83d621cc79981bc92c32ffc2374283942a28441418a0a8593188416447fd8efe1ff2491cc811b6e36e46e188ed21b5102e689840b1e8924662bb89010bd61cfa3f9d4550fe60be2481c14b13f5234e64c93c6918b21bc625489b88ae226a459c21b1ead14a62948f8890f71dac629443f8a5a10fa3fcc35307b91fae1d887ea839b085c3fc4035806a02fc0e6845716f11fa611189c68fb723140f04375844a397a186c37506191ef611087bc84b30f5c12c431b8ece0c6a3cbc71f23b51a7e1e98cfc8c7b13d491c45a18a7202f42d0443f843a13bc21f45d796d60a7a28ec225241d129e1ae86e0893b3e5c4a9449180763b32239c5d7166d0956753857704aa0be2159c78b0566332a234c0a10f25109e110906f0b1d106603f888c87ff010c013858321b609ac2cf88332876486c2828a771dae18c410c928522bd0c968e18f9710810af613686ad02a23e6a0ebc0450f2e45420d4cb9309462f72075c1ff03ee0772059c7611d363152029cd6d0649) (ReplayFast.packedGroup 6 0x402c421900b0232261429d872d0aea203c80583b70eae1d643c5872f1fc608e411d800d001e15942b382a105f60f94a1791911d860da44d38225174a41e40ee453b8a7a402c4c2903f278e14ea2bac9850726402c4078ab713aa2afc814882d10f215d40538abf0f1213b495e4575a01626144078ab7157e15d43c5900b130a0e4c4078ab70a7a2afc814882d10f2088c39c86fb157a2b042908f528aeb0e4c814882b114a17f4560857515710cbe5408ab723aa4a3c197849f1565261672784651ca92586098846c929b2ff4688936e848f07541234931822614ac77884fc92331e14934927e921312546e74905a55a443a363c6c72562150c8c64901805a3d4246cc19b075e077a465c8d725823092462c2251f9a263244ec21f26ed119e67d819907390576086815d08d901b6039806d08d9037e23380de9127170c3fe874f0d6d21be2dc82688d37356434d48478c0e3fea405c7570ece1b7a044cae70b6e02223fdce210cae16bc8e3890b05de0e423f9cd1b0d4e345a044c08912311f6e044899a8123022404841118112044204bc089012d1f460448b6a8f37022461d44138112104a3bbc0892181135604484d4863b022418e476f811228b218cc08906311dae0448e768ecb02244c5476381123e123aec08917111cde0448e668dd70224375471381121f6a32bc0890cad074604481d08e03022473a46f381122a9a36fc0891f0d1b5e04492ca8d9b02247ca46cb81121f42363c08913091b1604490ce8be302242f846c181121b5a18dc08906351aa60448c9c8d3f022469d469d81121b1234dc089188d1a5e0448b9881970224065467b811225322a1c0890a8517ae04485ea8c9f022436041678112059a320c089143517a6044876e8bb7022448445d7811224122d4c0891125161e04487768b0302243b1455b81123bda2a6c0890bb5149e044854c87cf02241f3420d81120832174c2e90a4d0706298821714d23cd40e041a18032423433b81a10899152e0448931003243fa29dcfe3047200344b045339842354228ac08916d60a8a258c4b109f6305a258c4b106ba422a07bc0f71eb112c627d945e893f174c2588cff093e480426dc00f1f15127e24f84b186aa313c63c93a2893f33fc17793b0892713ec0bf4459801a116212dc271046a08cc12d446d8112089461a445980322bd222bc697128910ce1a5940c8863003c1768e72885f0224897441f81121ddc2f6827e88174b8c56e43d9a11a0a7a1ebcccd036637221e9ca2f1b86356c6e38db7199236846e28d81045a167c1fb802b0812190c2f28fb884d309a421b83d707a647821ebc26904ca44ea1eac4f709190f4e1328269232e0f740bb91ac872f102c68d43618ee6413a1a4c225127d09a613482651ec63dcc134839726a20f4c25884b9095e128c1a4933706da0d821e9c269072e4d44132803918ae0d2425684a1266e0d7c1b0439784da099c6b343618a2a3802134c26518ea323413493511ec632141b08c9118ae12c425784a31912321c1b6c65317ad0d861328f63190a198c1b084b909610d861328c75191a09a49a88f63069200e464284a11fca321c1afc173228d0d26648869b1ad50cf600f829104810c5e1388317047d0c0604485870d8e1aec2e785eb0022395a17ed05b16890b9e13a8fd8854f02242eb429b80da05e2141ca25074a27ea12dc28b0b51081e14982912089080601c867b21ba03bc08b91f50ace0894870903683f30f4474541db88c62d2a0d8c59f0de5016621c805883530a94842414f818e265a0a4c2f91e2200543f992ec8277425461940898112116c04493c701ea053c3b283d50eba0f4c39c813b00f60f145e6413b829e2fd4044814917964f1c07a8bf117ce1c3c1af8beb0afa0a9409d8b6d03f208040d580bd03c22df415780231fce2ee20a7c1a9029e2f3404493c707aa07e410083d301ea2874a0e807a8353116c044414f8112116c5f38089029e2f8c103876b083a113c26d8c03267a124c5ee414f82922f2c1af813b16da48345be802317d61cdc5f8857b01124f1c1578bb9054a45748ca91a317261c245f381b51fcd05260a481b117250526044814917d610cc5b681a9029e2fd4196825b07ae10bc4378be325262f1c35481510602289a0d8c14917d606a407f83d707a6081c044843303f20cb460941a9829e05245f5832d01121d743b5842f0dbd053e0a48beb029e1b345f18089065a096c12183d708662e9c3208b6d25262f1c0a88301080628120a7c14917d60cb404483d707a610cc21792931ef505261ea83d7029e2f1c8b585b9065a05220a7c5b9065a02240a7842916e5053e0d4814f0b720cb412d824307ae0f4c62b924d04fd06a60d8825a829f096c1808b93029e06a20d8c24b17e906a65c9825b04d216e419681a8829f16e41968089040e1d740fc83d70ed610c48a28be302fa1ab40a78a268113096c1ea83d717a20a0c5e5808918462df45e3845717aa0c045c98bb909722fd49068bcd06da2bba0d4c243040e07e41eb827f16da05e467b40898112096c1418bcb17a206a44738b6c835306c45fa81a918ae2f44015808904b60a0c5e582690b3e0f5c1e980791ef61a8485341a984b60a0c5e581b117ea2e9c5e38301013a2f440fc8201172612d45f381a90ca6511c0ed917f179906c65e882831796022412d824b0362)) (q (ReplayFast.packedGroup 6 0x242a16acf2907da07dc16a45b19c321a9c70a40538fe2106c2d880528d8b004433a46c3824649ba360c34316251856390872907cd17ee30185ff230917be24692571e2117a6135899285a715b432882d304c5152e01c93b10022045a279c5191dde502c37f44db90e221dc40d8ec706fe07b406e42d5855e0b52226c0b9016a113201ac0bd006912ae7409280893f219c329926c891f4b14501444d8862007a1a0c78311390c6647c8d0b0956378217cc2710f4d0bde4a1904485db093c488403582c205b42f4889b006a013c13741a38cde19b44858e1e828708843c0806309e60d04996910516461d440f781eb028505261528f5d1d3903ee00c82ed0545034e32a80d30b2619da069c2f70e561c8c32a80d311fe136c17c40d38e661cac33786550e46034c17b854b089a0c6407d81490826422a07dc65521d21cd406987330cde1c8c17b854b089a242c07d8eef289e1d9c25883190ff248348b581a3258d113632a85d52115052617c80151e224714a20843b0cf615dc0a48f010bf5104e33b869506a6175463942f78a96164c32a83b505f6006439a947d05ee1ccc33b844d0637483423740fb81f63cf40b18725091d0c6632a83832376006463640d38e66195406983b508260bea0d0cca12906327a069c6550e660684007922f001a002c39a920d0a9611bc00885ef0b264854845849f045610d4900865521d21cac391831b046e17c43fd890b04fe034c18c449f893e19da2f7c7330caa0be4209c00f0343164c39a920d0a9611bc32a872b0e46068417c8fdb0032315420941a18a96483439a846f0caa19dc32a90e90e6a1cac27a848d1dde068490083b51f15152e214872b0caa17bc17b87230b22152c47f86768a9710ac32a85ef05ee164439580111216152c33b90990ba608aa2f7c3b5278d17562ec9092889b1cac89441a18032113489485650341173e0ca86f50ab516b6764939a8903031c213420b8016004c00a80912311065e1058480819f3f0c08a40118022065c84580ce8023065c06780110e621ccc83f916903c501b67dd948b170601b22d2c15f122107e69eb81f88aeb4f5c385430da7ae0c322add3d71ee1149e9eb8b3a8a1b4f5c3ee446ba7ae3b8a1e9d3d728250ede9eb913486db4f5c85d4369a7ae1f820f8d3d703e10d8e9eb87a086574f5c3ef431da7ae1d4a17ed3d711910ade9eb888685674f5c4424297a7ae220a11bc72b0e460f9a008c53d0022065c06791fd0b26234c90a82412102002c39587230bb6073c20983e70cee1a443498a7883bb0fbc7f540118022169406785890eb21d9c0ee853d046e10ac23785f10aee194c0598b45129900460678011241a4ad2123cf2d08dd0046008853d019e164c0cb907f0ec21d643b381dd101e48f463892171f16234c20f827f0016003c90083270ab618a4159890b1ef6194c8364011832e033c7c5853d048e48f4067800f240200343ac876703ba065c407907f11a609c4638846f065617c40598363002245b41b685ad277d091e29e80cf241a3b0211bc0cf032e47f20eec0cf032e47f429e8225032e033c83f88d3210217540ee92950e560d740cc908d258e1e6a0e7c5270dbd065e0cb8115019e203c0e781cb0072164c84681e51899072e0678197022a073c3378971032e073c0678115168a19b43378615077e072c02590fb057e31b4362869f05461c8449441cf817a41620cbc615044a32641df853d017a4dac805930d21c60afc237810b021a115c43140cfa6da14f4067419180f23eba08ccdc70972341a067c0cf11a64dd2067c0cf06d2046440791cf0e823f442e78247076e234c81b82371c7a159c90e8197188a0bf40c84197a06e158c2c581cf038e175c7d780791ef60f4a0c8cc291ce5033e067831d044a14f408c83bf0466064422b81970216077a067c297063a14f41b48119056e306423580cf05ad11ae08c8369063a14f414b82b70e823e3c23585d5044a1db473d446b83aa4f1c2374297863a089429e819b166a0edc14b857503be2d8413742b7856e143415b831d044a14f43b387590ec2064423581d5038e042c0869327253a0b4a235c53d063a0da408c85d508d64dd22eac22503ba31c40ff806d18ed143618e8369023230ac067c743049e0814067807925c90ade18e82250a7a17bc15b9107130e473c0ee431d8a7a0da408c8115063a1d6460c8629032215d428690b32216473c73d450d86d20c7408c850d0bb2259a286c369063a203c7bd853d0322306422e91d120e90c761b481150a1a0c722bac6fd1759143629e8369023242d41268fd10a1a0edc615431d8a7a0da408c831d0aea173e3c589408aeb0c742ba83b70b9e075429e8369022a04649e3846f1f1e1d0c0679037046e15948a38d790899173e4078f7b06d204549e39074863b15d41b4880f0b9e3dec308831d09fa28f46df45cf8aea26d4360457586d214f408c87410a1a169c2ec919e8a8b35b42a2453b827e14120f4c0430b3e07a21b4c8d306d214f49ba448989162ef424443698232394c29d85750b9e0da460b45cfa6da26b42e78e531c9e073c3b2816f0aea071c29e824708de024c13780cb20e210ea2e7ce530a76203c2e745759ca605cc40785750a76173e01c8c4c8aeb394c29e8173048e10a4237878b168a2ffa29dca7120110da685b85d50b9e1b0c0ec87368233) (ReplayFast.packedGroup 6 0x9bc3b58093163e3c5437386ed0dde2cc45838e4705de3c12027c4df0486013c4ee871715ba48942969271018e1c746a5887107261b9c3a686ed0dde3ce45898aff0596067483e404f89be013c81d41c5a44a14b47de874b1a95013e11184df04860ccc0e281ff009e349c23892250a5a260c38e8d4b13b60e4c843447184464894296898324e21c746a5887107261b9c3a68f39220222ec56d41c582c2137c08682250d5211b43b9819d04a62bbc4b9847080fb00440538b4f07ea06040b0888109be1164121807d167906061fa807901160434112818108760714227845b124225547584035891600d4008851d8cea48946e3448b80222cf424584ed0022122c5a7803508b2090c1fa8dbf02c2220403e448b806a01e4008822516a62d9c96a8b5f09c240ea01ac459048601e4008848b1d5e093426f8035167a250403ecb2513d61e44574403588b2122c03c8eaf006a0fd400886750a3a177c4a0922504a61dac01a84df04a609bc03e808b01fe06ac2fc854e8f2328e495e454f8a5a130c42d88750a9d17e62fe8e99285e22322efc48b08b209341218079002208944f280a7163e2c545718b4f25aa189c60283cb16523ce44018683104e0c74386937e8a3b19d40458265027e48946748cf318c201142bd85050852339a245c45907ea01e40088675011603fc112930323964b54110894103f617e4912852d24e221644388877080e3ce4763843b02c222044438a952606031c8e585fd0486122c60782ab0585122e04e8225091607240ec86970ed60afa245d225262d0fd603c822525aa0fd222cc079011609fa1fac079011635b413f408b81160d5ca028e88811704342ef808b021a10ac2ec80110cea01e421a93810b72042c1128f6501224b5422c81d907e911660088791044a04340e28f65041619d428e851f0a721d747158449a606472c443889b0c4247a2045c10d00f210d4085822501163d9422c809087eb0fd4245844916911166744827508b12206440891092831e247f7487b803e093c4a2421b8676086a366c87b0d991b0e2b38940877f139436141438b86050a067c3bf019d262e00590bc85371dfc53f412f825e0a6a218c027148503f62be80fc8033006421842e78b160b9a459c78711650e8e1a883a28faf02a41098f2680ab3d8c02a438786b20e1a383c3930fad0dd6758837483af0fe40eb456f85563f9a29ac2a90a69069e0d387068437086c2b746cda2061b3231dc4e50c7526161968e408ecb05ac3b249439286355c69f849b1a99250e73c84b51d0d25062b886551d2524a69958cc8923326a453481ed132221ca46cc57b0361121e2438f6491a714bc93f899f0aa115d633187790b7215d433e86da87830f0c00883c08eeb45046df41c5817a02d460e8225038a1dd404848c981a237fc70384951bc522be58b90f314411a667ef86992439226e4e08b16910f2b7498280a6910b0f848118b64910737146408db71b76178c91a456d8ac615b43488c728a234dd42888f5490db009c2c1917a90c747248af481f91d6282a3fdc45b08751fe6019803902fd1f8662b913b02fd1f7e32a80d30cf11ec6011949f0f2604fc3d890068fbb09e48cb435f80720d7a2a5c0f10ca6152a358c5930d611d16a0686748e0700448f9436986d2200c163462b8b2643e2180c7310602463224bc9c513d6276c9128b3e890f01bc03a8be887bf044c6178d0686ff1d1c0898d0686f719d49128d1a86f313d46aa843a85771ef49cd419585822dd20c8cb2d092e0aea08ac44f087503ce157907e80ef432458b83cb21da2cac510821b024601dc53389e7022a2b0407990b316420a0414580c916124b840c5837f03e21d141ef4115a1da432408a90c9162e288434a90b50c5618a42ec8d59167240745a0407780ee0644560407781e601da0c8ca2121922c5c59c901d025300445a04115890e029a03bd0c9162e288410d824d022a42cc4a18b4105020a2c5848399115e209c40d837b05ba04d494180771f5d03ce4f38b210192432458b821f21660a2c58490ed16560a04126819100222d041cc812914e60de405381951a5e0ad45998f3d01e614e4730419193ce2c8406490c9162e087c859828b161243b45958281049a250c53392e103160de40c892c886f32c5c1e58a2114e6048c05381f11a5e207c1bc46598a5a423a273c229223104a61969405162e279c59c822100222d0432c8703014e0ccc57c824d21da42cc7ef84e705020a2c16e927102522c22381d405162e00445a0804916120e643778b390f12279c11087dd10e622b438187190cc613ec5aa47038a5a2ce232cc01116820cb4a028b1713ce2ce4110865900922c24381882d10f21f7232cc32d280a2c5c053833315f20e8c00894050f222d0459c8b170f12279c11087dd10fa20bc381937f16120e4c0cd909d0c5a08d432c47dd96721dec29685548f071e843c18d2b08163ff4a0192e88f074c943c18a65042627923d0c9dd162e2b74a018b148f074c945718f2f16711db65588abf13aa500c560475398e23e9a39cc0c906c51cde781886d1455121e58b8a21090e2caa397c0f9253119ee2c3867b08751cb603c8f6486ff062c0f8881f06fd13e660a83dc869313e47ce415d82ba0d221d1c5630ad60e8a395c22711b11c96082852f12311c2e2768e7e8dff1afc11b866d0cde))) (q (q (ReplayFast.packedGroup 6 0xb43e3810901c25144176859317ca1f7c33b81631d663bec0858e1e85db1954845859317ca511c95d867702c63acc00887a7274627ea175c207000a44ea158c849279109e61358068840f03fc2038f55000a00b43e38109000e12d43db82071ebe0ac415c9312840f03fc20380510972407c13c8e19285e2e74103427988c2384a103cdd919b60ab480f4005805a1f1c25c823d01fe101c00282071b660bb47aa420785d6001401687c702120384251823d04f209cc01982071b52194c2c982f7002219dc18bc653069227ea17bc6532761081e2c98be50fbe3e2c3ed8eb3240231141038d9a85d71f1c257802d047a128c002827904e60baa176c27904e617ba002c2ed04ca00b43e3810901c2001425184af097208f43d782f7062e01a4659431784ca01a464a8ca90b262f9432a916d0cee3acc1a98fbe85ef1ebc3e3802d047a12d4084800504ca0bb417b80e10946164c034831717ca19545e2801113f50c5e6498c9722da514427a83018a6e45ca17bc4a3097200b46d982f700d232ba17bc02d091a13142698069197232942bf859d082a1e54419943c85db00b43e38109000a08f43d78439086a12bc251827504f60bb464a85ef19510bb6132802d00d10bae6d585ef1bf90ade8e59303113607eca0042a381ea0c0422e82a3056e245c165c65312990ade2ec80f5231a1c9c36f42a381ea41fa14ec03527b10a36090850c84df00d41754257875a4f6a096c0350259083629889188027002c0098257125d082e0a280dc8403187c3c290e483c32e8401a91f483bf15c417782a283ab00d423341d1806a4f8a0e4cdd112123722046c0350119071e37790491fbe19f416e881d056d06660c586ef0ab505ee859828d05ed05de310934e82e30c5c0058bf682670274086c05b0955042e787935a81bf432c88240cb9b3a029a05bc9330dc502ce01a822503bd02be45d90ab058d025e19788d68127075c61240918f9a07bc4bd408b8a521d2c1df4055806a3f0a028ccbb19b612e4666404d877250141ab804d22761c0c028404da80a0d5c7b1834d065a013401a822507723f348df83db054a06ac09f936b21be14e405e84510a7a326c1ce86eb02ee13dc3bb8435145e3a340538055149228bc0458d091a3602440158409111a20f404188231a8e1c441d540919bce31a469f8d370046170c3d5408b9412038c08487c30f8a1ecc41c9175287a39a42528e6a80ab29246d980551a42129470e40559a3a3fcc68f4051806a08940bd88c5016e074a026c035009a12dca02404d87724daa01ac08b012600d4085810d044a3ed411f804b23c6315c2b185650196501402680af02c204c493e81330dc209a4190404d8126043401a823f0ace15948f1804b1ec6022c085804d00a2071c0cc872f057e0a8c4a280b308dd014601a80cb021a478c0258f63021608940f08051012211bc04b805480a3042c01a8f631f6a478c62b810d047e159c0658093280a022c5d7804d1fbe01441c982690022137c9c28aac80a32624370834909c5013604980cb280a043401a823f0ace15942b18c5723c6012c7b1808b0216089493e8907041a11b40e381990e5e013415f89270546262c3f7805081970894086810b0126022c025803523c608fc2b2815f015e05cc62b8f6320cd02be0ec81d1057e233428a408b812600d4085810d044a066c1d980af02e605bc0af8f631f6a012c8f1808b057d02be0499405012603d404983b3015e012c15f40af8092004433a8093033600d40858225052209bc2c080cb0d2e037c53680ae81bf3ed413440af827e371c6488d6b1be6262413382ff014e168c3f687ad1ec63ed45ae91931bd200ac4944093806a210a045c6d7087500d601a80af01be02bc22d803506ba004433a8171021604340af80af03924564049835702de0d440b9808b044a10ec36b865d040105c6085810d006a057c05781c922b2024c0b781730116089425b82bf0dae1fea057c093006a0d5c1ae8225002205c405781d5009619d47c8876f04030e5474e92271bb107567298034815f02bc0b8c035012605bc0b98225122a02f413882bf03c20dd40ce841d1c3502be01a815f0216043411288cd0b4a0bb41b04093806a1d940e3816f02e6022c11280af012609bc0658114815f00d41ae80110cea09c40ec835103aa08048e8816f02e6022c13280ff027e11bc9e38955083a0a940d580af041605c464484a9191505c66b0817084170a941c9884b198a43bc6678cc7045e1794387864319ae0fe42be89f482e3008c5e191ed00d102be66d8c911b2637cc0408023015e47b48c94035821604341128035280a05c446694231e5207640ea83af0eb21d0c7c78955210611ba0b8c171006a5014045810b021a08940259037278e158c2b282cb038e0ebc1058091053a01e47ea8f311e02026a165d12b006905c601a81712845060634c832882e305c40858035280a0ebc81b85670c4505c601a8225280a071c0b8808b206e158c0c0404f8c9a11f201ac0350116013c27d84a7021a042ca27845720fd013e112808b006a0b2c2b68049094e480c67f804f26310b2e27d80348303175c13f407d962e0e64584404f8bae39f4131403582160434112801100f20fd422c8243006a060426f81611102029c5a7807d009e279458a8ae3244a4b5459486831172472c1298961127a) (ReplayFast.packedGroup 6 0x15cc68381a702720ba41328d451a7a31bc4778d5683b7307c6a78c2f1aa6237c43b932520763b1c434814b0505067e3b0842f0e7e034c7b3846f1e5a4b4c11f8985001e158205dc6bd002213ec089866f0cda1b443318429086e10d426f878b0e12365c39084610c2a242c0cf850904d202ea0cfc657238e177423181db02921d1c82985671a3102ee2478d191a2e319468583ff19e9005600a943505c100562128421163a067c210842502fe2c74178835b1ca6108c20e86a10f16235413492c3243e0f0487884050cf600543498d63046e1cd489c8f2d017500567ce801508350b862128421163a0bc40bf835b0846107435083c50f1609a4961921f21e219ec20d800b22720b82202c78b0dfe10121e2c42508422c740cfc4230842107421286a1033e044c60a854505e33aeca368d6c833f10740cf82691d7635b47128007213251b4196851f0ac615ca0cfc6a1033e15141788c151405067e75d8d6d213251b41e2807b1e82067c2b989f7140515161e2807b243d0bc61348c150d42044c24782f11a2e31949358cf4880b1b6c84d84050d26151234dc4fb1eed14c60bf803b0875067e549819f1386293c5268a4b119e40b20cfc531153e274c552819f206114c634d89cd15322a6c064853112f51a6e818905d105a2a8491989ce86570f44063832a8d3308a41ab80791e61197630d8f0a81133b04044464d8ece115c98d843b25ae456a324cabf185a2ac231ec98313b518ce6ea826d190516961ef8b9b0a99168e1e685a28b2316441f2429d855e1692018c0f100620a748a34625810611162f18833106e20fc44c84451dd613fc8ff462387ee3ee49ae40df80c6037a30bd08b1c31037e91d88771d8e037a2fccde70e2237a22fac4e51f450a361e7828c8bdf0ae49e3804b241a177e23193748627048434482970c960c4a2ebc6450c920a5a192c023064917462c6869b0c2d173601c81e08b53029c1998aee8b4b406c1204591a32250ba2b6c819111d1586692916d032113ce846879a82e309c40b844a98076044a1b3c6ef06cd0da61e88368860f031c17e855b100e0c1c45d4263806a1d4a0cfd02b062105a64f38b59158100ee01d812d044a158408b8ba10b2205b40b5842b1eee15b40b485f501e6067a0b4cf6320fe05ac0b6856d289e116c2c881f305d613cc1128f3700762e8467f8169045207dc25482630e86244c157866d05d201ec6e94561825a05b40b5842b0dc104b6096835d1ec504b627d812d085a05fa096c561007604b42d4456189f610b47ea42b18562158208fc11d023e1e720bdc233046a09340bd45a3831607c22c4c6331f911606589927715fd15fe1458ba88ae70f1403d8d088acf482468545639a9e230c617413994561d9c09c85af1309153e81d854d8226353c68345159c4a45f2000d0af0001019e13580668a1b287c9168a1689a73a7ca538aea893f1a4c24f420981d208220fdc13703f512de0a88a448953100c7b1438f871e28920efc1df146a0bea253c7ed21d5128e04090a92159124601c8c28891740844288ee08893031c4bd41a58a7e11440d2430f9bea0d9a16cc92508560b6418786d926750c3e9ed878f20190b9e9238a8085b3115c49242d7861e0b5a15bc04b02fd04d652e89fb06622962023c43508ae10e4023817f009610d421c8457008e05fc83f8439086a115c023817f0856108c2c485b9026a0b9c62b85d1101605fc96b918b20920adc65b88c8856f05fc07a918b18ae3f547b29423057e0adc9058e1a856f36fc28f844905b6186415b4135887210d422b804713d205fa023c42b0872108c0238135086a115c6df85d905b24a3400d8a0285b317642e6863d086a17642c4823f001e45b46f08d13094637f2023c43508ae36fc62b85d9008d04d621a84571b7e011e173842b0872108c22b84350b124a3402382ff09160a8c09a8ded1aca378416c8d128917115c21a85b31e0650346b842d98b461fb43d6883b178224046584135826a2f2400891dc826b15cc09a842700223de2023c4350872115c21584231ef6367c1518745251a41fc6f68e0b1aca322400d8de1008e0b6223ec1f1100a0b22213cbc9231e109a238c3b91d29119e328838c88b319b4485854c88af1b3c13d916e832306446834427a5063dea1d4c61f0751101e064842687eb052c28243ab8c420ea63bf8638873b15ec3cf437b8486100a1bac8d9117506ee06a81ba86c3171c3cc87f6869316e4555412f9e6e04ba19ac4f918c90c861108824862f0834a5240bb817611ba180c5d906b21892176c0351f4d0bae4ad80350921081e384837a83473b8443b8ec704420c441368c0c82c7287c19a8af682bb07344dd89c880e700d4112812f130201cc49f410b806a3ffa084c06f00ea0572067c43923c102de3c780b6800f23e418c8de2800b1f1c016823d000a128c6d487c7005a042407084b9047a00146d984af096a36b46d5945122da13d42c98300800b001401687c70212038425184b5104603fc1038007019e2f9438480d30216034c32a85930d6219dc0f183168217396c8459201054a0dac1d440cf800e0bac1038655000a00b43e3810901c203fc2c98be517ae08ec33b8eb3047e1c8406785430346002c4fd93452745001e1038005005a1f1c0848007094612bc3db810b21161ac4152901f19d5042e1038655000a)) (q (ReplayFast.packedGroup 6 0x1cd428f8449261e0aec5618a53002a133c52e408b839a19b433781db121618643b3851f0cc6041410880f713ce277c4eb83d1019a27942a8878510ea21c423b886110b6219420784bf08f214dc4f192cd0116046c26e89e081ef084408281cd0cda19bc0ed890b0a3e03dc59c8ae50aa20f44063887310ee3ccc76387d71582086c2678b170b1e03744bc8789035e051475e421ba0ee2a4a07bc66f0cda076c1088105039a0044089890b0c321cd428f86630d42086c132834906b2133c68382f1163e2b8c55f839b01522c1c54a80f70f710bc610881050aa21e14048887d05e2051405481af06562ac21a4c211020a147c38483490f0a47c47fd809105e2216405492350aba29da1a4c211020a147c58f8ae315da266458a8b5b07a203dc3dc882710ae22848b080dd265e130c99481af013e4d740a2844510a903de79c884f10ba21947ad8c250502103c8e6838b01ee2cc4887808b1651086e337866d020a242c30c87350a3e198c350838d15220d2410d8b14871b084408285510f0a47c4048887110b201840318f39150648a445d434995c62bb45488d9911fa2bdc3dc834f1e723c5c45d81f504860ad20e6c66d0cde076c485873500221c2426f8197039a13bc4f28a651a9e2ce458f8ae306922a4410d8d99162a2bdc16c9098869327941808413162a3fac57b812108e90736337866d03b6242c39087350a3e00444fd89bd11ea23dc5108a1f142207347708a230f0a2c2c3de8a03141600542678a1683b71cd4390869f03b61e2c1f641db8cde1c842a1869f071a076c1e2817e83b71c843c583e70e6a0d24337893311fe19b407b8299071a0044390878b07ce1a4c2a1869f11fe147c0ed8dbf07de15320edc01103ba076c68943498e421e2c1f386930022290447f8348871b1c843c583e70d2600442a188ff0d3e0ffc39a811307d20e3452083498a3e2d6c27083490a6e19c21f4c1f303fa07fc0be86411ec90f1603c87f9047d0d261e283db264a00441a48a4104460fa200ac0150022088c1ed801d0f164c941c9873f06920f145208a5b181214dc53143e994b63024531801d07261e2c5c243c587b6005499280110692290446f887110ca35d41e286e70df614a458243c58022005499283db069229041e28d7511be21dc76383930cc600743c5873f07d206cc88d8b0087d335d429788df10ea216c25f847b0a6e2c121e2c9c51aea276a1a4c01520760cb4992801104460f6c3c5869312720f9c30c92f906924cb200ac01109c20f1449c8014878b0f6c52083e914c1005600884ef078a137c337878b0d261b2c1f3862900290f164fd8a150a5e460a00ac01106ee108c7df801502d600e4379411189de0f12084c11102110d9e1cf836688bb394c15f44598d4a29ea036c03500d900be01a802e88a713dc34c40b19ca602c2217ce531bcd09de01a8276883f007478c415d827e057220dce53153907a613581e885774c3c15d42d38d2e0b4a202c32d12610ffe0778bd2878b085c469416f89d63bca088c16f02210c6628f8318874300d495941d1a5420742170c07905c10d4e1a9817a86130f44184830b08f90c6e80c87b885d316b44cb42e19f6e46a460741a79516272c6728a9081eb3f1c9cd401d81ea0b8400e905708ba0ba4230937509c63e9427a84f7034d0ba62c686c6803b0ffc18d8e5308c2117417482e10bfa119421a84370842101405489f913e6187c1e2801d13de0e849a744059ca617f46648ccd19ae3164667826d0eb50ffe18d801114c90c6e18d801114ce0b84008831b07fe1fa426f85fd294e297a1ffce5308c211741e2431b88ca0ba4170846108ba004426f852f1fea335405483ff063626fc08281131a290ffe10b8e5309be17f41ef89f1294e27b21efc78d1f010f163c68f8106350ba607a89d5002203d45298ac105c2137c72985fd05d204fc1e2939b10ee229422e8437084218d4230852f191637046f18f6b1bdd0f1607a8ac105c20ba427d8ad70efe13dc56984df1ca617f422e84610c1a184456893a51146218445883c509c611e41ea868d1d262b2a1e2c0f515820b8427d8ad70efe13dc56984df1ca6198c8bb910d159a43e474942e981ea0ba455f431b8022394c8bb941485d30b8426f80f51582004452982130bfa40443a894a70f0a108421b843508ba0ba472981050a5e024417880d506363af47d4814512450c6e00880f514a606140c68acf08a6236a178c8d103da0c82174ca530426137c50794a714190b8607a846108ba419c83f800684b341fc9f841a7a3a2169a09cc6510ed102ee35e86c909f6137c08981390a3e069c0ed80bb283e502c29f85730c5a3c4a0d3c1390d7a1b44210843509f6137c0d3866f04b1069e08984df0a7e118c2c9867914ea194c38381a70ae60b2e6a79325185d04e627d81130d7a1b442148421086a137c2c9813904b20b2c33c42598cda096422c890b0b6e0944515854f07bd04e617084fb086a108421b84290da21b2408986a10b2604e427a82e90e7e39b44a642e985c21a8427d8435084210dc21486d10d92164c09c81130d7a13d411b819f0b5e3cb418d42e18d4213ec21a8421086e10a436886c90b2604e435e80f50e3e17ac2e8841f207d076e42f8c1f1a9e30bc6a985510f1221dc992903b09023b1c0d9890310d104e608984df0cf229d40ed86530bb6) (q (ReplayFast.packedGroup 6 0x21c0a48aff0dde0edc344868b02ca0e4c0e9871305d610ea0b2c7850e363c742ff82b082930ecc9ee40f7805e285c5448b15161e277458b87850ad221c44278c25081e21940848b110432187c589852101ee176427a86930022127c1d3886716361b6c23c88470b022adc1d98ea281ef2a2458a8b130a422c3c0178a1713ba2c5c3c2856910e2213c612840f1e72042458882190c3e029c0a4853d1636211c4758ab715e2172c07b910f01a6096c79e813c82931b1403a80a7162a2c4c2908b0f005e285c27789dd162e080421e8219003a187c4238bcf1fd22ada084c109162600bc50b84e513ba086458b8b0f0c3e032458a8785040215a421e887510e221dc8178861109e3b1c58d8c2511fa14b44238411156e042c086c479099641841db8afe82172a2458b89dd162a285c0918219129e25445ed868d09a2029c578868706a6134c2fd87a0821300bc50b84e5098a277410c8b17161e187c064894f12a213fc23d8109014e2c5485087850ad2148443a887710c23b1c34688fd15e22a240088b1b108e2adc1d987bd0afe2b72084c47b005e285c5ed8b1481a72c5c06989dc81ef2c5c4ee925721da090c06940eb8b8602ea069d3a715b902eea0092610e9e3102037cb17162a02f452e809d13ba2c3c88d806f1d8e285c43b80ba80df27740648b150f0a00bc52e852f064100be06980bd00de034c075802f03a2016c04e8455162a277458b80110a020f0c81a852281d70044069851f013a2c5438b89dd1636230443b8ec722362c3a069c06f162a1c5c0ea80b50a3e14f458d877b118221cc45680d30a3e0e4c38c86ed0a722c4a069c0b5006a198c05cc45b267502d601a826f01d60424085406f962a1c5c26f84fb09ee029c58887810d06155c43a88b100de0cb4954807580222c6a037cb1509f6029c3c084df0e2e155c43a8861016a13dc58884df13ba2c5c05c805b00ea01bc0b2846d018203d205cc035044a4d5c1318af10a721b0205ac4fb014e137c58a89dd013a02d405c810d074102ee00e8785247629a4a1980a7163602ec58940cd802a1e2c5a640bb802a33b204acecf1a9212e4a17408b820a3fb2027c04f00420eec1de801d002a13ec08984f50f1610a47aa89a5091102260898d4f14ca279455f80a908c632ea027c04f002200841c985d904ca13ec08984df0d4210dc21084290596345c6328d0d11de342a027c011003a00841c9801501121bf4790804f0a3e137c5ca84fb022610dc21a8967065a158c286898f0c1d022627d80110456044c27a84df00420e4c00a878b198210a421a82690a223d549ba9355009e02244b385130d99022666090a11f822cc45838a6513ca2ca450f86f500c618ea027c4fb09be007400a8f210d3a193c28f87370b4900860108011002a007427d84f518721d04089845b0a21008600a801d187224ec84d40158f16022c00a801d004224ec39f4021802a10d4045804f00423d8c0034021802a10d435d82370cda19bc485878b0e46161c796801d011600440898f37007200ec6a18020809f176400a40218cb6232200ac011009e12a4027866f004208fc713824101120ed4a248723003a133c15282650d421c2400a8d171a3234042bd919b112e1e6420e91ab1a1900560088c2f002a353a044c04f003a19bc010808b0cda1e2c573808908521b8a044cbab083a0222027c08b009e0254003866f0022008411f8241099e02ea04ac66f004208fc04580110f16044c1ae801d0d361cfa027c66f0042090411f80cd0cda00443c580d30e46013c0898f3706ba4c6467f825f1216244c2a18fd4809f19bc010920d0e6608fc066808b0cda013c11b890b000e1b449698246809f1a4c35e86bf13610086066800b007a008434886930d7a29e2010c039007a022c003866d0cde03dc11b890b0e46034c3998037007200f4010800f001a033404580110f161a8426f86d108de3cb42f88d7718aa165c2f684f522da250c28c912718ee02540cf83bb2116099485381a1197a013c3a392791a9e307c9878d52809f34e46a08d351a3a013c68140f7807a003401b808b0f1600743cb873e819b10dc07b80cd0872513a066c08b0022140c06640f78292510c07b41498f1624ec0e740f7811619b47df842d11923e9400340cd885a001a045c08b0e421cc439a851f0cda19bc00880cd09be10d42a186d109f602ec21b84211baa242c0898f171a122e441078c1f24f2354c6a786311ea64c3c8318747099e123a066c0cd01ee10e4a21944e81ef1c8439887350f1603dc528845b0cf503de336866f019a1cc439a85f301ee0524231845c8293115c337876701161cc439a80110962044c68481490e8d03dea2785d5155e16ca066c7210f160f9c349808b0e6a14dc22d933d0391022e04581db252e03343378182819b022c22d873527b619b433781db12161cc4008878b0d42033494b85d304ba14dc231845120a603dc0e682bb1bc249ec24c8a531bbe2abc3ae85f30fc244ec32642bb895e011c7048d65042309a491441cd87ae06cc2578cd281ef414c68c8d0b1a1e32ec2c1840901060ab422240cd89f6022e0e6866d0cde076c48586190a3e0044350808b13f626f45108a111432084c0638a1f0f0a47a42248c2d1446404423b857b1745022e0e6866d0cde076c48580110116299c52a8a6500222714487890d0e42) (ReplayFast.packedGroup 6 0x37145bd80b11ad238642148e0b007a019a034c0010b9a01a401dc42900020bac2ca8039005a382c01d81fb163100ee175832d029200eca0f8679168a079405b81371ce60772034c02d065a10a45fd402d8856379c2dc84350846382c6f8810f04ca0004001cc57095a3862000c02d0002106c70a400181f223c407c8ec503aa379c68c943d106600041fb802d191e0094001826510de017c358817119b236c425a823101c638443c9808308a237e2001c66301f23b140ea8de71a3250f441e87af10663b5c00083f7005a0cb4647802517de000c6b4822d008648a4218915f0c8e039c4a982790efe0bfc34282c1018e33640a0814701ca1acc5ba8793116e364404281f0800700b433180f91d8a07546f38d19287a20f43db87af10661fd4647802502e209c45db8db10c2e336411880e3054a02ac8c98069096a37c40018e1105f24d7c1608dd7055e468c39a8d9109ae222c2878df8815720cc3ca800101f2379c1fb8d1903aa323c012814d00ba382c3c9842101ad000607c8de7005a346408a82710002336435881b4800300b40ea8c8f01f204541388ec51bce3464a1e883d0f6e02ac0408d910972185c15282af000206cc6eb40ab9a3203e46f381d5191e009405582a50972185a08ac0f91d8a07542dc8de7191e35a4134924081f300b468c81d5191e106c0588b7b1c2a38646b485e91545039607280e31c063c446d8402d83aa323c6e280f91c1600b413684351c2900b607c8e0b1a3207546478dc502960094214802d107a1ebc8c984211be103e60e880f9083a37c207ccd1902ea03e42158e1481f3103c26f8d1903aa323c6e2814b004a16e415e826d232646042bc8ec50f4a38643ca91511a461314701865322da4cf422d811501f2146c5818f770c2507562168d19086e05d470541d19bce12bc68c41b589723862016cde71a3200b421a8e151d8a10220bac4af1bcd043e70a810f086a382a087cde7004e043c70c8585081220f43d780450a0a05348bc8d1920e23712087c045004e115c21a8dc51c1605448bc85050f4a15643ca914f095e131c68c854b1c05035e0418df9089e37c46f3807f1d8a436c8a891b7106a1e642288e1101ae048c26484cd0a0a12d47058e0304da34641af8dc481af37e42288e111be2167476285b900b6379c06a80d717de0d8c42a88710e92187c2e2843b00c609b426f84b51b8a155c68c8173147d00f66b48cd910de039c2278df908b638442dc805b1ec609fc0588e19007a222422c8aa2807b15f49e382a5007a020c1fd859f0046010c116879301c205d42e388910f5a1ed40349175027e06ac0da810f1a3105d63528aa281cf167c06a80d70046010c1168bef1d8a379c1fb90a7114e50ec282877f10663b5c8af8249024244dc45188a9102207c493380e702e9073e2ed84f300424ec20e6ce091bc232242188d6483130e4c0c441c98eea060a062c0c501b902fe1d080be834328944f58063152d01d600a8074833f189c81e9365058d06260108188830736dc2168c8082cb0e0c17a8e3d203608ec86483c082b310bc86d8e1482930054370413d8c42031c1e8822124c203d49878e9f28060ba4438887d00ba018479c8f5b11761794040810b021b404c05789a282170f4c1b18109a2be047c3f640af818e02ba07bc04301a502be0c58187015d034e2f28081004601a4a4f87a50f521fd443f853505ca0a2203ac01d00423c8449d90f080df2c54017c06f13ba00bc52e8213162e2c3c30f80c90f0a13b4297847709de1384053840f142e0ddc588406f805e297458a852f00de116c2148e0680df2c3c4ee8b17005e297458a852f091601d42f1806f163610f430f821301921e1423b801d129e2544069809d015211bc60685370b3a15ec5898f0b0de211fca1040d3961e277458b802f14ba2c54297878501920c8203ac02f14ba2c544ee8b17161e084ca53406f961e277458b802f14ba2c54297848b087a084c3c2855510e2187c064847700de2c440ac8b1301a6043403a40d3805e29745888159162614bc4ee8b17161e084c3c2855510e2206c245843d05ba1234891906115fd01d60178a5d162a14bc4ee8b1704261e142aa887510c201bc588868d15e205645898075041a2adc43988ad19fe029c1b38aff1c8e0abc9ee406f80ea2c544ee8b17161e00bc52e820d156e1c2429782130f0a155443a88b110b6187c0648477081e21e400e894f06ee13dc86a9491014e489433a8c490cfa11e425d8e9700de0acc35786030bfe33bc37485bb0c4501d63848b0f13ba2c5c0178a5d162a14bc245843d142e30bc0898573040e01d423c9061162614fc0ac8c3109ea2c4203ac02f185e044c1038075162213d4689407593ba2c5c587802f14ba2c5429782130f0a155443b8ec70192285c47e820d156e21d4430861f08ee1044085402f80ea2774587802f142e032406988fd1d8e21dc21f8b1481a7042458889dd005e285c10c8b17161e187c58a878509de15a41008871087a3ce44278c25081e03dc8178b1b0a5a211c55b8149014e23ac57885cb221e034c24184851e960bec09e414995122c544ee802f142e086458b8b0f0c3e13bc100843d01ee40bc58d852d108e2adc0ce84ff0f0a15a4438884f184a103c43988ad10fa042458880c9129e25442ec84f5140e0e141d3886715e207d4102897d07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x49ec050c039015100ae65f85fd285e336c6f482ad1bb2028401c80331a363d546488b9d114e36cc419823101c6324466d93751bd20fdc01580ed08a237cc8dc8dfa8143336c1568dd91bd20fdc01585fd285e32fc152829d1b6608c40508dc7248a08e40548c9104e2346c9ba88a701da114407188331ac22d8c6fd40a1807a336c1568dd91c1a02a40508437192102a6908831e8143022461b8d1a80cf02a4002403d826e137c152801d007a0f74765803318c610b43558265117e019c6648db71b8648ac6ad40678142019c6f48ecf1bca357c14e824b1b49019e033802b095a385c9148d6a814349ec6be809980020ab4033c4ad19b500f601e858b085604dc08a82a5206e3d22029cc59055a320a01ec137022a137c15293d5007a210c1cb823a807b137c09b8fe5022a04dc26f801d000209947a480390876103c65f82a5007a37a4666927b1d9e379435282ab053a3694118864301421724444883f00a6357c03387e701aa0b040cf8099236a3772029c43b054a35cc3728b4700a636da050c4df003a00041558de90d4a022415286070c0202846af8d73168e029a050c6a50b3e11648c2888907f6267476b93670c8d00f608a81371e9200e401e84ad1c2d014e0299248807b04dc26f801d000232fc45388350f3220cc13284ad285e336c1568dd9053a36cc05090030b9210c46e3827100790286118802707ee00740008cbf0c0e18040a082711ad6167c431933f0086188c05082e30f25050626f8089054a2d1c45f84b71b8d04de08a84df01120a9483f908b0b2632ec00e8001242e4f547c58ce318ca342c0078583081220f43d781411a2e10ec0a3813702b209fc4d885b5088e51448d2415984e207a467a4147854a41fc1568d09242e422c09b83c882830a949db82751a0e210467a41378cea0d6418089b0822b045407f84df02534f5499d4115811212642578593054a4f1c33c86531bbd043e152908b01fe02249db82a31d96000400d854881f30074000408981f2137c04480110226280400a844281f3043c4de8a2101f2287c17480c91431043e07c80890022044c0878cd308be001a087c0890022043c2149414821f013c05380110226057407c8663021632ec60f8d4f24f249849878143095626e443a8d53091e052c03788b1219206dc939410b854a47f207cc0110112044c07c810b009e110a085c011011203e40898a01021610a49ba40f98022044c044801501f22804085c2a51c0e4f1c18c40f9886e10d400a908d0022044c044801d09fa131405c84df0002004415281690c0a0ab4155809d084210a4992806f0fd614cc6a48ecf07e6361c1f288ed287902e68eb89e48113007400082a508c6022400a87290e6a3a7490b908b0b26090400680f9055a423450084f30cee0a7c15080b91ba103e604482a508c6007439a85930482003484592171d3a1ca400a908d140213cc33b829f0542334c05cc047059e195495b868f2535022605c801108c6044c22d8051009e029c07c82a509be0cb428f801d0002004415582ad02d214dc3bf808913763d4c418887100de206c514810b015226f460f92528217298c8268a5a81f30044231853708b602e402784fd014e131421b8421086a248c5ef932b2496367c054827f0486498a05cc011022602e2079d33f008611a2076c421267503a63ec818b0376168a020c785286621dc4528ec710e2206c79c887d031a149411083d10c42031c19582c91eb6053c2249063226e47a4020859f010202942bd810b01a5039e0168f5e805f029c0088b3d01ce0cb4304802e81cf0394008833101ce2bf40a8813f065a0cec0088a970d2a137c00885d90dc6431c5a0838f15d2495c31082430325039e19d833101ce004457e40e781ca04a410c87890aae21dc7639325003a0004008897712ea2a5c0738ac506a604f457440e7a92a2c92072c01113d5035e63284b9192102c6112803502f902ae544905d148d021621491e080d30abc0b240578b3e010c24e85c6807b35944e88d6a807723ec191402d88c6012c016859300760ae401086770ca6117c4a6403b88c600b4025845f05ee2532016c04b08be177a001c2510aed0006000804b19b200b4647842d1bce00ac3ee8dc5086e10e47058e150d5a000c1088d68800700b4647842d000210dc7058de704e6000a016c069010a00b4058803b1b8900b600080850a96380c2c98069007a1a8401c802d1c2a379c02b89711b8a1ab470586770cea1f6c0088405022e05840b686c301da126c16987291c2102160348db1007a1a84000802d1c2a38642d886a51b8a382c0b9835f1c0603a4214815900ae20cc138880906ca0bfc5f940698b9a000202bc02d04d235a4000804b19b238546f38ec501ce490201ec0571c3200f40168e151bce436c41a879900d23714136914d1be212b42108e0a80af00b470a803d1bce01a46e288e71ad2436c41a879904da45346f880570002012c66c8023214e16642cd855d0b9220cc40487f500722fbc2a585931c0602140798dd7015636c4077833d240502ae0538209124a0dbc03787870a4d0216000907f054a012c66c8d9101020a1c56a82c106d61452034c03d1bce00040258cd9004600e40168e1500d2386462b8bab04ca48a46b44069807a379c00080691c160d7c2508e0280d329f401ec001009633640168e1500d2) (ReplayFast.packedGroup 6 0x261c00786a8801b000c025800b086e0094001804b000a03fc0064025854a000c83f80050002006c65f93d5009649ec0298067004a0144022853b004f000c152907f00364f54025800500560002012c0030096025200dc003009602a2002ca6f0007000c0128005054a4f5400d80371b6e4edc013403780060a9401b8065276e26ca032c003000a046201bc00327aa006c00280250b72009e83a802b1ca6000200dc5ef01ce006c13882a5248a3d742c5856522d2000401b809d00064f540128089004e342c6f48c851bca357c6e485e905521c446c28b4113d61b4c610863108c61cac59284071679009e073801b04e20a949228f5d0b16159413291690002000c01384b918ca345c67a89af008621b40ca8c3e804f0a946488e171ad63764021886d187e0aa41608b8f1b25006e00193d50035000e0128089054a27fc0128089054a47f40018674804b0a949e38025054a001400e91fd2116099490b8593000204fc013827100ca014c93d85830a0a010c6ae82ad1985019601282a5000a00742c991fd004e002c00191a30131009e0018ef5196e0262012c2a500d24f5499d8f55003a006c27b82a5276e108409f8001197e122427f8025192237a46f98045222e37ec47185051066099441f80e717da336a012c2a509ee006c244801d276e1084013813f146601ac0008cbf097236946428ddb0462190c071802507f201142ce935526ea445c2898ddd02ce178c06087e5101a1f1c3d78009047a0194051808707362e02035c001054a4edc65f8c651a16346c6828d0d07ee08c4321859d1eaa122488b8d0f0a82229a013c3d51ea9006e83a8005803a006c2f7832d000a009c8f0810b0035009e0d4801a800b006c01b82a5000a162c12040058036028421b800100d60aa4210801b006e0a9422f80d50da6023c0d58011000a31946868d0b1a2e009c2ce90a71f161fca002c01b006e0cb415280bf08be00040028c371909001600d803700020a942c1943d107a00140a58f8b01ad03564d78d8518f6361c2c1804507e9028613280e680d7108400d80011a12372c21b8dd50af6320c31980450296117c2828dc880370004005801b00d6108402840958842002a035c001003601ac054800b012a0284156843718b1028604a800b086e320a04ac00b00020114033814b014202546ea40a18296019c022800b00023b9404ac57b0a0a10a493d406b9a120ab465d406780b64a443194051999e0ab46e5401b8152006c006800300020cb40508095010a32fc5198051232237a4648943d04da20f4033806a815310d4005400d801610d4152800d20fe0282006c01b0006002c00082a5065a0214015800d206e210c0b0816d006a15947d78763001e1642006c00100160cb4042802b027e32fc00d90531a2e31943f9826d1f360032050c003054a164c65b93c701331ae44a64095827e052c001808927aa006c64284b90cea324200dc437001500362108d0c8007002c152801b0da210d400a86c900063ca47cf892503e6164c90b8f8b0476003404a83c68007006c00582a501323a742c986c9086a1b4490b908b048209fc00692db0a86176c2fb80031c1d02663648015086a1b4415292171f160f0c006908b0792066c04ac27f0b262f94a0593b107224b6c2ed403d86b209fa00dc00100164f5415284fb17c200aa007c2cd054d002e152800b276e3b2c007907f02fe00f40878d12801f0a940058e890251002e152801b007a02a49e3800b06a2422c421933a801702a415293c71ca6025400d803d0142026483f859321163db4825824106ba0d5c005800d001e3acc06a83c101da3dbc9d7867281db412c15283d920aa0b6c14c86530e024bb206ac2a51d3a5114852846720a9026615293c701324cea050c27118d5026604a82a501524f1c729801b007a04fc01c88431ae6057c0b5903704ca159404c80a1199a37a46428d5f1bca008c0218f9908b1028605084ad285d028615287d105a20a9c43d80f1014102661328e53007a04fc93d809904c102a604a801b007a0a940bf907f23c1028625688dc812b006c01e82a500d301e4711401b854a006c922921723c1006e669801d000238242bd8c8900d236fc136801b010a22fc7068de114ee4d742af8839106a227c3cc85c90c0e19aa00dc2a50b660074000907f04b2006c044854880d3334c64480230142007400082ab1b16382415293c71bc201a41fb935d1b5620cc41d8231012a383483f908b1a2609c407180f31ac9025611882a5278e37841fb8e090af6190c25c8d131ae6359404a81cc814341ec07c40958b3e18043f1402b8bfa02540548095005612cc07680fd01aa10dc050805281ab025401584b301da114406a40ed99aa02841568dd281ab02540158cbf0bfa11bc07680d52422173451b8cc681db3b940508dd481ab190c11880fd0942436c4198835107e1e6421080ed01aa334207ec03d19a60ab49088dd081db190c11885fd0842035466780a106be03f477a40d581120ab406a92111b9903562f18bed0c4613fc2ce853f03b2372a04ac02b197e17f451993751eaa025402882ad212e2e7406a84b91a0a08c432184511a1e03b42f18d0d0b3a188a06ac5fd00563d5404a8051055a425c5ce933b086e4dd45198cbf1a1632146d282310c86038c228805120a6377407683fb0bc6020c6f58dda8153)) (q (ReplayFast.packedGroup 6 0x21e46b882d10a640842f1802323d6232c2ce80450af60324413881b09463dfc81980d3023a085423a406981f2279459c806f11ae20ac452882710363ce441687bf043e0f2c001803b04ca258c4b28621018e21a487b88f31176458401180810bca15ec2cf804301a6012c1b18121023e129a025c8bb00860204011810c8077000c5488abf0076012c58f89e5143e018c10c8b39002e48dc18880a70f760d3c1f88af70242054c8698d4e80972ce44f2801706b60d3483280a715ee2cf43bf85c3079e1ffc3428ae320d22c7c583861f0dde11aa01dcb3913ca01bc46b882d10a6021c4f28b39152201bc3c3803b143e018c025403b93ca2ce403787870076012e39e8b1e8077279459c8a9100de235c4148811043e026400b8b390b8609ac053835506ee022457b4017967227940038c8100762b8c310804b00de087c46b8017104e16e479c88bb048609ac13f8a908097023460a80a08077012c01d809509ce01a204ac04b011b000c55f94050a9901a6050804a8077001c01d809b19022ce44f28a9100c6287c24984f7014e2ca43bf85c31db622d445280a88097001c01d809b09be2ce44f2806f11ae012c54880690efa287c24980a68097012c03d4089862a2ca2025c01d00022ce413289e500de235c4148811000e00ec04d8c81084210a421a8db91b6e022413f817b008a160c053824315ee444c282403b800e320459c89e501fe025450f821900c62a44025808d014e028c037807b09e2142c0f781eb02f600ea051cb39011a029c3bf804b000e32044f28095143e018c548821901fe43240018af7157e0f3c3428121280a41a4a068a65160e4bfc59e86ef01d2490c159408d800e32044f28095143e018c54885d9011201bc3e981128097001c64089e5012a287c0318a91043203fc051806f00960c042ec8b29024602dc40083f102ae137c046909922fa100a05bc9e515c6025450f8b39000e32040318a910c42012c1bd88ba809702dc0258cc8816f2ce4053877f13ca2b8c063862107a2025450f821901fe02e412180b702de0eac59488a3114222ac92b88111e722bdc7ad868524ce0f4c140830d052e0b740c289ab160d02e659c80a70efe028c03789e515c6031c3108095143e086407f937d117620041f8881122262bdc05c8abf280a47743f88b29147a3e8a05ccb390172181c2958b3c816f16e44f280071902025450f80631f5a2a42051c9e515c6031c59c8621000e320404a8a1f00c2086407f896312ca1e1c46b90f7002e227441380810b723ce404488bb09e2142c0908108812b02dc051806f012a029c01a800719022c7c13289e51672235c41688530efe29944b189650192232c81083410882011404187b101c200e408b40b793ca2ce4051806f11ae20ac4528095014e2a44054d001163d028e04a80a180062afc990851d1679026e6df8d07190205fc0a68a1e812b279401a8a6504262ce404a85b9182a01bc04cc553163d02560448c1500dd02260038b3913ca235c41688530112023e27d80870a61022600389e51672235c416885301122ca43c38067143e01a403d8123011e04ec6df80ff0a9a026421480948133287c09189e51672235c4138f391052218410f86a10d1a134457b874f06a6005c80b837515c5025623c847b032214e4598408f800e279459c88d7105a214c0448196811b137c0038531032d0226349808906f24b5c2ec8069143d022659c89e5010f103c6128b1e80f7000c55f407180de01a459c89e5043204fc03392511fd6176403887b91d8e3ce441590230726008459e8ffd1cb21f3c0cd8abf06a62b8c7ad8281046a0e248808a750ed101c64f2821900d70c4458f4069827e27945488ff100c6019e0038c8080cb062c435405384260662028c4fb011a089401a812d267500ee6ca828d15ed00de1dd80208067044c3508207183e48946a78a01137600dc0199396806f14b491285888067044c10380031a9e14b450092251c1a384c21b845b08c611446488de919b637ec31290da806328540828a5a805749cc5094027890e3be2012c02d057d006e32f8f54801f0864159855b0f7e082a006c621018e0f4418483068017016c21b81c9030636fc24a80311b79001e003800b0b26003435c4007801610dc00394431b7e016c0c184951b790036005800d2886001c02d818316ee30f401686a104d2370c6ad922b1991001e01280070d420034016800b0b26510c019843716ee0f1400d8f7b249650340078f61231e306c06386a12496492421b805b084a13546ce877101e9006e1919283007607f4102856b0ae20a5400d809a804b001c350862b0015001e00380a7086e002ca21913b04fa05245f24007801600cc00391388037112c2bb40078016510c03c82730036001c4578d2f28b1001e00d827300f209940058593288610b421b805b000e00442138d2f1fd610946bf93b10ca60344433897b089207740648d65129637b2003c27d04e601c403c800b0b26510c00380151ef6423494140078016164ca21842d006610dc213944f1eee1094200941f0aee044c32981a5000d006e006827d0016164ca218437281a029ca0f80b6801f25bc16b400da42e002a002c6a100420012005d1bd086e1f74067400580f64f6c0534003854a000c025800b000a006c006802702e605840b68ef51d8640dc42185652632) (q (ReplayFast.packedGroup 6 0xc5608817006e4f6c5498a2100c613e46418077018e2b9483490d325e101de007806900de000c560803716821dec9ed8a21102e279c110821b1d8e21dc2b4407192d225ac4f383ad07722c2418b8a6680d708d4119833c80d301a4510800f0f120f6c0018ac113ce01ac5a0905d14ce19641128035072601f413b819b28d628ec059809d0182147c190406b80d6029c0348a21001e1e241ed89e70442000c5608071072601dc43b887d1d8e20bca0483e315260cb444d83a302f62b948b08869013a016c03992e100f607cc0ff876318ed01ee88f8ef9213a0a4407d823503bd01de05384ed11bd01c605384ed264901ae0348a21001e01ac992908f09be147c2968075168101ae1ed839300422d041d2807d0092299a034c00f0f12279c110813f00d2029c0358b2b1a66155c7b4887510e221dc43e8a9310c23ce4763903b105e048c09f878907b6279c110832d28b201dc572916126fe0cac04e8393035e00845338b4100fa279c09f807715ca031c022824311760b0c3a78281077e4734599406b827e003c3c483db0ad213bc4388f691e722a4c035832d28b2495c03b824315ca3014590406b801e13bc81d40699372003a02cc02100920d741ca8efd00d9014e5498221200a037a01dc32d102900e6910806d14b1009e2e3891d123e42e200bc539033a005c0f1401f802a269200bc51705d611ba007c07b002e0cb459c89e5001e01bc0138a1f1fee49447f58071067e0cc434a817b0bb231145718039072600ec01086e31ca23a9400c8233003d00ee4f28b39001e01bc00b832d004e287c038833f06623fdc7f5817b15c600e41c9862102a2052c0a29251054a013c59e8ffd017a011412188bb00763ce445088f2808b0ad469785cd03a500ee1d280c70c42087c3c383cb11764df440088050af61c54388885b0f7e07c4261841922c100e6310821f0f0e0f840bb8f2f104e15ec0d8837c804f2794007806f043e2ce400b832d007601148e5817b15c61884013807900720e4c4428f2f104e16e479c90c504fd00e6053801723962ce4196817b09ee2ca4341813100f20bb453284df15c601bc15289e5003a00e435380531ffa47cc6ec4053818e188410f878707961c24029824311764df40c98801100a3ce4401885b0f7e209c18e91612046178401181b3037248242614053a2861d5c3b384f3201100e659c8ae30c4201bc3c389e5003a0eac3c188a3114222c479c86af1176198c12190092285009e0078017008a472c098832d01622ce401d817b15c6188405389e500de087c03c93f11faa00e4121825311763ce441388a120460eac1c98b5b1ffa16e4013800f00de27945718b390c4222ec40287bf22c202744298b1f128e10f4612840f25fa10ec2068c2880734fc409881811fbe0bbc9f880ef00f23f54396813104fe00e415b842308e6016400f891b089625b2022c03b13ca003c037821f16721e1c02283e1105a214c00b832d167227942ec8079011d00ee4f2800f00de087c59c8787002e2a447c1804507c220b43df803b04da01aa01dc00f00de279410f8b390f0e005c5488f83008a0f8441588a5007501161c980211ffa0124728403ba48618e2007c03b001e2c7a01dc9e504260864532804d143d003e4f280c91672187c1ed8017065a007401d8b07079a0114132940514ca50340c58b3d25fe1de4377805315ee432457180010c0601a40078f15143e090c0e34069865a19f41b688a10c721a8c2cd83450ada171a029c6ef03160f34029830b060a07c495c40538dde0f3417e805310420c0c8914045960e0f344f280c91672187c00b832d15225014532940d000e062c59e92ff0dde011405392cf0a8e287c594822925a9011600b832d13ca305450f816311fa1a541b687b8807741a41d680691522279459c801715c600ec053832d008a01fe3af87550ec21c140e786dc80d341a41d68017065a007440b912b07da0fac01280cb0eae07d41498329064e311400c823504a9011657189e51672005c01d80a700424f6c3c782d902c62aa447f940b283e18b201dc61f0ffa1f04450826706f9005e59c896312ca279400e80170076000c55f804506ae0d641a58a1f014e2bdc10c877f0d0a0f3c0908083163e187c0648069160e41a41d68ae3004a000414083691eb64d9c03f8801100a3ce440185e31022214c450831d1f660ea4283864b073901a64f28b1f01922ce430f8017007601141ab8a1f06962bdc09083cf06b2029c342877f0432000c0348abe81072c7c00b803b008a0d5c50f834b15ee04841e78359014e1a1459c877f13ca08640018abf0c3e03240418b0700d301a453285a10b9e2cc2041c9e5002e00ec0228357143e08640018abf1672007483483ad15c6009418d80da80d327940648017007601141ab8a1f06962bdc09083cf06b2029c10c818b06c61f245b84045967227940378787008a22740648b1e808b2ce401d89e500de235c41688530f0e09944b18965163e47ac465873d20420114011808300d2021ca4f812303ad021e01d8017023a049450f835115ed01a64f2896512c62ce401d8265000601bc07c8069157e2b8c58f87870e7a021c46b882d10a64084041802311960114064821f0796005c0f8808923ca096c0c78b068113000c55f803b00d22b8c4f28b3900de235c413881b002e11d45a1825b160d) (ReplayFast.packedGroup 6 0x4c1c1219318803700941968ad91e8e2b6c148801b008e4c64119825317d2246c77c401ba0121d04622905b0a6e116c248801a80f7014c00789eb00fa102a019c07700d2019c005832d001e13b4350821700a614bc7a98873115a21c479c81ab281a00cc33a807d00f62ba203ec6210892500c85188ba80ef01a4033800b065a0104007821700a614bc7a98873115a01f4037940d00ed01f6033806900160cb40bd800f09da1a8400e93251aea16a41c9807985160092019c00f09da1a84029940d0cea27ac24b8079006501ee1b3803315b601e61d6942280ef43248348afd06ce2bba034c00f042e014c2978f5310ee229403489cb2002277a034c00f00a614bc03c84ed00d201dc2df8669272d01e62dd861d23e101a6007821700a614bc7a9800b00ce01a448f891d10e622b40d5800306ce02ac54383ad20d21ef45414077801e085c029852f1ea6002c0338069123e24742768877114a3b1c4388865109e000c03b939700f201f430588950f2a20fc545821704023094188911b17da454403d852880fb069c0294079801e014c3c2861b00f218da03bc52f0cca1a9c7fc865d23e101a6196800f09da1a8443e882f10ee2294029800328124b3c2e18f230ffa01bc9cb861d0c36199c332866900d23c2c4ba932111e901a64bb932111ed019e0058041001e13b410b80530a5e3d4c43b88a50356000c4ea892d12562acc0338a810b863c8c3fe93970c3a186c3338c5a80cf099400186a1001e007401590c9049a01bc5188fb716de450c99286fd0eae1d9c1c981cf0e7500ae001892b125a275400780531ea621c440d8f390eda2ac432485bb0b7e18847ad8e9f089222ec09e80f68017010400784ed042e014c2978f5310fa20bc438881b1e7206ac001800b13aa24b44958ab311ae01bc0388265069643241bf876d1562192409f80670b7616fc3108f5b1d3e03dc45d400b8082003c276821700a614bc7a98877114a21d44588069001600ac4ec84331126272a015c06900160eec0078053042e0104276852f1ea621c4427887507e206ac3c280bb0b8601dc54289491e56284c015872502b61f542fa806115e6027c08e809280ef014c00784ed042e02ec2df85bb0b8601a400587090a5e3d4c43b88a510ea22c43c280030866247448f80770cc63b643a7867f0c6e3c2c03cc5e304022a2a03bc4330f1a003c10b80530a5e3d4c4388865003a28a44d28a87151e079c93b8a8d08f22412005c00f00a6085c034804109da1a842978003003a19d403b80bb0b72170c03c8afd152e0d2c00580851b821144441407980a6003c276821700ee02ec2e186a10cea01a4020852f1ea621cc4568875116206ac7de8033061e0e4c03c8a8508a61b5203cc34d225501de3508675001e014c10b8069008206ac4f589d90cce00cc1a6800b17f208a496a89e080d3003c276806900dd01c60298003001e27540758a8080d34a9400740418d0a003c276821700a614bc7a988731e6621d4458886103561e14034807d00ee01040568f3b065a199c043940d22560e4c1d68b0d031606fc252868d00e1010603e806900ee003c350852f0356010433a8083065a1a9c043807920be1d54114812f046644ac01682af1c2611440d289211d9a05e2041c04100a616fc2dd800f042e14bc7a98875116213b40418685079e21dc4528871109e20443c28003247e06dc4f5897712ea1994592861f0402309414b85e71e161f943f191370f4621148e09111062a049c20a404180a616e403e806900ee003c27682170a5e3d4c43a88b1003a0eec3c6940d065a06dc331841f0e76269437b86f904e208d4a1f84e90aee105c020407780fa01a4029800f042e14bc7a98875116213b404181ab0112419403b40838d0a0cdc041407780fa01a4007821700a614bc7a98873115a2a5c1b3807720d22a1a044c68505fe1a840898d9f06ca1adc68385c3091d021e3508053001e5034409867500662892041c5c30d6d01f6007821700a614bc7a98875116213b40348083003a01f400040838d0a1a8400780530f0a000c056925d1e760cb450583df244d01f6001892b125a275434283cf001e13b410b80530a5e3d4c43b8ec710e2213c43a885b0f0a16ec2df862f052e178455c80c922360c4404f807b0f3e175c374863f246a12ea03dc5e10dda1bc478540778d0a003c10b80530a5e3d4c43988ad00063ef41b3833713962a1c541891d123e0eb43de407188a62cba034c00f09da01bc19992a48083003c10b80530a5e3d4c43b8ec710e23ce443a886110fa000c020812b0686257c4ae89e315c218840a78f5b1d3e112419585e5009501060298003001e27844ac895715be0104593405380062b04007806900de014c1dd80711681014e034806f001e000c560801d00ee029c0299423004a2884140923b10e201ec533940500220d2c5a088eb15f101ee79c89e7044201f4572906921922c2457c8b21079a062c090873880a7003c03b80a700d201bc0018ac113ce2a4c0298a2100f62b940418b41102a0d3457c808727562c82043c00f00062b04034806f13ce01dc053805314420134533880510f227f2041c00f00ee029c4f38003158201a40378053144201ec572804d14ce007453488711e720094140807d87022c8203dc04d14ce25a44b589e720d241945848317168101de034806f13ce)))) (q (q (ReplayFast.packedGroup 6 0x2712005c0530c420004007801d001601bc11188c3211e3d4c1c988711e72006c00689c5003e0184162401f8726090c003832d00aa4c1c6bf802d008900367a988711e7221e443e86211ff647bc3c28c2d0892418c7ad88bb004631441b88373065607e400681450d460d1c76a915e8037003c029806f04463d4c4388f390c420b047fd91ef0af6230c196800313aa0cbc324844911760c9403e400b8582003c02980030016029c276925f10ee229414d801b13aa0884015401b80a6002c053800f09da497c43b88a5053621c479c8001003a006c4e28a471eb60a0403e8025065a0e4c1dd8d7b14d5006e029800b014e003c276925f10ee229414d88711e7200741dc801500c23d6a00ac227009a272c4de94051da60874196834b13d648fc4ec400b80a6000400787850006002c4ea89c5009a0ee44de881727c215a44e589d910e2091479c8c0513bd002e029862107a2003c3c282211dc230b4224906310ea21c48f48ffb00b6204479c85b90af63d6c45d85e50486167c0058015007a291a00ac6a1009a0ee4238881727c20cb4501802706262a12005c0530c423ce445d80431eb61794117881b0046000c004878f001e1e14529892d158a2a041ac8c51009630441db839305090026010803724a900060298003001e085c2978f5310e23ce400580a700020b0431080090036013c00a803719be275445d8f4d06b2007a00dc00f0a5e002c05380010012014c31082171ea621dc45288711e7206ac3c28031007e112445d9063132a016c12185b900362a5c40b8fd704fd006e000800f0a5e014c01f84490016085c3c28f5320c6188443b88a5132a21c479c88bb0b3e29dc89b8ec7029e3d6c01880a700121e3c1e8887510b6000c020801b07260e7c40b8a868083167c53b857b008608bc40d84df09de015c2ba80d307fa130200dc52f0892016c10b8f5310ee3b1c0a780a5114a1e1489b88711e723d6c2f28081045e418c310887510b621f40d5801b01fe04140d6832b0236010450188171fae01f2020c22906b605e201fc031001e14bc00580a70002002410b80531ea621cc79981ab13d6276c88a8c15183d00c6007852f0016029c000800900a6188410b8f5310ee22944398f3310ea216c43c81ab0f0a000c01888e513aa27ac1d68257102e044c4de8c1f1396265431b84ef1a1217042de85ff0e1a1c440fc84bf10b219143118111037a09b45cf403186d6003c297800b0002014c31082171ea621dc4528ec710e23ce43c28f5b029e22ec8319137132a46cc2cf857b06c1006e29788c7097a0ff40574009801e085c0298f530356000c037908f20ba0e4c0108d2b12ee25d43de88e88003003c10b80530a5e3d4c43e882f0012000475f806e8003002400580a70002305400189d50016029c0d5800f00a61e141bf8a0b06b2056c0318a808003006c004800b014e003c10b80530a5e3d4c43b8ec710e2206c3c2801d006e41a460a8031069e0d64000803f09de04140ad928b24a606841cf8aee807f003c10b8a25142a26f447b88f51426280c0c5839f22422d0c0e0803305be029425140318356002c053801b182a044c83480370f1e0024007821700a614bc7a98873115a3ccc438881b124a3ca4683839303ee041408181070062017447b88f503161bbc8908b43038213647ba82dd0502128c16a866328f21d0c01f85ab12cd006e00580a7001e085c029852f1ea621cc79980031562275c01b801b15d10026196800f042e014c2978f5310fa20bc020801f001201bc02f804680c30a04012405f80be01bc00580a7001e14bc0d5801d0f960e4c0c4800580f2001202fc06f0016029c007821700a614bc7a9887d105e06ac02f87cb1f9e06241418091066206841a98afc80bf01bc023cfcf13d50026196801f0016029c007821700a614bc7a988731e6606ac0049069182a24941c9805d008e276c60f911480bb2c340458a24808f011c1968009003e002c053878f1e5207dc0d58c15022624942ec823505aa0abc1198913049e1d0c09c8387289e194c21481a51299011e00580a7065a00244928393182a41a400f804700ba2a5a023c00b014e3054023405d801e085c029852f1ea621cc7998a0300ca2a1a023c00f0a5e014c0d18a1900c60242004c00b014e305419680470726000c00f8ac5125624b44ea800f00a614bc0d58785003a1d1c50581c3118e080c277809100ba018404f81870012213455c800127920802023c00b124a029a00fc00b014e003c10b80530a5e3d4c438886500060074010878b009e005400f89a1008e00dc1d88abd157622f455a40478016029c0108393001e085c029852f1ea621f4417902900dd010600580a7001e085c029852f1ea621f441780031562010401b802100de0e4c814404193ae000c558800b014e003c10b80530a5e3d4c4398f3315d22bec037801b80362a0c0208063182a2842020c053001e085c2978f5310ee3b1c4eb800b014e21cc799800315622bec037801b150600cc49b893510e2206c04880d901ba284405281ed27b6095c1c98adb037e2d0c26c8103094500ce02f80c4803706ac40b8c15075a354c88a8ada8017003c10b80530a5e3d4c43e882f006601bc814839309da35d482e807700d2019c005832d00821a8443b88a510e23ce40d5801d004a0a0403d801b0c4223cc7ad82c50b72) (ReplayFast.packedGroup 5 0x2ba41cc8adb00922844459833115062b6400e83930d2a0cb400c8c4500d6009200bc00d001e014c004806f04463d4c43e882f11ae0cb43e58393000a072c350801d002e05ec012828b00363974017833107322bba00dc06d08c601ca00bc00d001e014c004806f04463d4c43e882f11ae0cb43e58393000a072c00a8bb106763974003c00700a90056196807f263d0016006800f00a6002403782231ea621f4417800b0002271452a87cb11ae0e4c1968015004200141418135116605ec523400580020024037800f001a014c4e287cb0726002c52a82231ea621f441788d7002a00740024015865a029c7c18333148e05ec52c400980160004029800f002a271452a822120d2296c0048c1520ca029c53586670dde435c1c9912b065a0d349734009801e00340298001002a271477088771d8e0884487890d0006044c4fd8017014e00245238ac309f200cc47e80d9066a030c671810123c9002600a8001001629548348a5b0006005c053800914d61bbc0078053138a205c88c8359072607dc86b86630bb2259c5dd4017801e000400a89fb09de003402989c51dc221d4458800b14aa050c52390c914b2498c4758339036e090c5358663083e310a00ac011002e003c029800d009a434c500925f10ea22c405389eb137a005491286b4802f02f4a02832d009a434c5008675014e014c00780171ec6006c5128143152d006e007822100a6029c00e92251f7a1c2c6bd81c50d0219fc2bd85c30bfe17e466d891d0c45005e0078221017a005c00e8053001a01348698a0124be21c442794051f8a1d6486883b9004a0a3c3ab832d0cea029c8648271046a08cc13d931d228e078433085770b6e103c6128b25247e2bca00bc04d077200340058053001e275c5748a1104423b8427788771d8e005c5418817280a029c196834b247e2b6200bc00f00a61e140a1806311fa029c0f78471065a41ca006c001001e147c2968521001a005c013801b14d5005e006801f001e1484296851f00160004029801d00de005c4e28a5514d6298c99288e10df60e4c19680cd1e862b9c0538f8305e64b0c1998038802f003c029806f003a00444f58973017a4c941c98017087a0804592400d801e14b4000800314a60044562400b8002000c007800b0a3e14840068023004e00445294027a6161bec0088a6280470034007800b0a5a00040018a6b158a006e2d08972801b003c005852d0002014c001806f001a006c27784ed014e007c505805114a5007e00784ed014e13bc26f852d0a3e000403a8a6b017a29ac05a8a248037031c111862111be03d4a008e9f05d221c4011857b1e7215bc7ad400d81ca)) (q (ReplayFast.packedGroup 4 0x14529800f00a61e149ed8e9527c2282c173832d23b22aca004c003000a003c006805313aa3b8443988ad0002294c3c2839300220ebc5628ab50dde44c44bf85ff014e30540018005000e2a04007800d00a6275477088771d8e21d41f882210016000450582e709de23f406c84db03de3dfc0148154800f000c00289d50002294c0068053001e001c1c987cb00de0ef43e983af158a489c86c8ab4800f000c005800515620004529800f000e01bc3e9880f2192029c5629423103e2aca003c00f001a014c001800513aa3b8443e882f00162ac40008a5307b61f2c46b832d000e029c0108059072a282c92d8695049a0114001800b000a2ac419680130002113452940078d424a1c01a822505c10016006800b00a6003c004806f04463d4c43e882f000a005405384ed000e275c3e588d728120e4c1968f47150601540998072800f001400e8007076601e2003c00500220054053800900de003c003863d13d5001e002800700220054053800d001e014c004806f04463d4c43e882f11ae0cb4199817b15fa260c2d44007801e0054002800900de0034461908f065a3c0c1c98006802b0014004806f001a002c00781cb002e275c4f588c3211e0e4c1cc801513b5005e00281cb001a003c029800900de088c7a9887d105e002c3e588d7002e) (q (ReplayFast.packedGroup 1 0x3b8443e882f000e000404b806e8003000c00280071502003c4ea822100a6002400080a709da050c2e1939700e2282c01d92268003002400380010006) (ReplayFast.packedGroup 0 0x530006003c006800513aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32987 : (runProg 6 (evenMask 217) (s32987,get4 s32987 0) p32987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [25, 44] [32] 0 0 (by decide))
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
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 61] [32] 0 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32987 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4920,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2757,(R (R Z7554 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,(R (R Z5194 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u42 Z2090 42),(R (R Z6794 u24 24) u88 88),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3023 63),Z7768,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u42 Z463 42),Z4100,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1343,(R (R (R Z5524 u26 26) u90 90) u103 103),Z1343,Z1343⟩,⟨Z2300,(R (R Z7068 u24 24) u88 88),Z2300,Z2300⟩,(R u127 Z3163 127)⟩,⟨⟨Z616,Z4452,Z616,Z616⟩,⟨Z1473,Z6064,Z1473,Z1473⟩,⟨(R u49 Z2546 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u15 Z767 15),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6556,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2815 63),Z7629,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z250,Z3826,Z250,Z250⟩,⟨(R Z1074 u81 81),(R (R Z5288 u103 103) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u42 Z2144 42),Z6844,(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3071⟩,⟨⟨(R u15 Z518 15),(R (R Z4200 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),Z1382,Z1382⟩,⟨(R u42 Z2349 42),Z7101,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3209⟩,⟨⟨(R u79 Z657 79),Z4676,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,Z6156,Z1514,Z1514⟩,⟨(R u49 Z2609 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5052 u112 112),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1886,Z6669,Z1886,Z1886⟩,⟨(R u49 Z2920 49),Z7677,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1129,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1129,Z1129⟩,⟨(R u42 Z2161 42),Z6900,(R u42 Z2161 42),(R u42 Z2161 42)⟩,Z3105⟩,⟨⟨Z567,Z4348,Z567,Z567⟩,⟨Z1414,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1414,Z1414⟩,⟨Z2401,Z7135,Z2401,Z2401⟩,Z3228⟩,⟨⟨Z695,(R (R Z4747 u72 72) u112 112),Z695,Z695⟩,⟨(R Z1547 u90 90),Z6336,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2660,(R (R Z7508 u24 24) u88 88),Z2660,Z2660⟩,Z3399⟩⟩,⟨⟨⟨Z152,Z3719,Z152,Z152⟩,⟨(R Z967 u81 81),(R (R Z5109 u26 26) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6730,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2961,Z7726,Z2961,Z2961⟩⟩,⟨⟨Z406,(R Z3984 u72 72),Z406,Z406⟩,⟨Z1248,(R (R Z5426 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u42 Z2243 42),Z6990,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3121⟩,⟨⟨Z595,(R (R Z4404 u26 26) u90 90),Z595,Z595⟩,⟨(R Z1442 u90 90),(R Z5864 u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z721,(R (R (R Z4820 u26 26) u72 72) u90 90),Z721,Z721⟩,⟨(R Z1630 u24 24),(R (R Z6381 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2705 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4935,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6488,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z7558 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1048,(R (R Z5224 u26 26) u90 90),Z1048,Z1048⟩,⟨(R Z2130 u106 106),(R (R Z6801 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3031 63),Z7834,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4116,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1350,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1350,Z1350⟩,⟨Z2317,(R (R Z7084 u24 24) u88 88),Z2317,Z2317⟩,Z3177⟩,⟨⟨(R u15 Z620 15),(R Z4484 u103 103),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1494,Z6088,Z1494,Z1494⟩,⟨(R u113 Z2569 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4991,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6580,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u127 Z2847 127),Z7646,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z3831,Z261,Z261⟩,⟨Z1085,Z5301,Z1085,Z1085⟩,⟨(R u42 Z2148 42),Z6869,(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3087⟩,⟨⟨(R u15 Z530 15),Z4252,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1392,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1392,Z1392⟩,⟨(R u42 Z2355 42),Z7114,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3215⟩,⟨⟨Z669,(R Z4696 u112 112),Z669,Z669⟩,⟨(R Z1525 u26 26),(R (R Z6240 u24 24) u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2623 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z940,Z5060,Z940,Z940⟩,⟨(R u102 Z1906 102),Z6685,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2929 49),Z7682,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),Z5341,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2198,(R (R Z6947 u24 24) u88 88),Z2198,Z2198⟩,Z3109⟩,⟨⟨Z577,(R (R Z4369 u26 26) u90 90),Z577,Z577⟩,⟨(R Z1420 u26 26),Z5746,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7158,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3234 63)⟩,⟨⟨Z704,(R (R Z4764 u72 72) u112 112),Z704,Z704⟩,⟨(R Z1552 u90 90),(R (R Z6352 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2672 u36 36),(R (R Z7512 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3432⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3739,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z979,(R (R Z5113 u26 26) u90 90),Z979,Z979⟩,⟨(R u102 Z1968 102),Z6738,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u42 Z2979 42),Z7742,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4000 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R (R Z5430 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,Z7008,Z2249,Z2249⟩,(R u63 Z3125 63)⟩,⟨⟨Z602,(R (R (R Z4409 u26 26) u90 90) u120 120),Z602,Z602⟩,⟨(R Z1446 u90 90),Z5930,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1648,(R (R Z6388 u24 24) u88 88),Z1648,Z1648⟩,⟨(R u49 Z2719 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R (R Z4952 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,Z6520,Z1782,Z1782⟩,⟨(R u102 Z2796 102),(R (R Z7562 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1057,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1057,Z1057⟩,⟨Z2135,(R (R Z6805 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z7841,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4136 u26 26) u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1361,(R (R Z5536 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2327,(R (R Z7089 u24 24) u88 88),Z2327,Z2327⟩,Z3195⟩,⟨⟨(R u15 Z631 15),(R Z4504 u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1499,Z6112,Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5009 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1859 100),Z6600,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2870,Z7655,Z2870,Z2870⟩⟩,⟨⟨(R Z273 u38 38),Z3860,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u82 Z1108 82),(R (R Z5313 u26 26) u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u42 Z2152 42),Z6876,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3093⟩,⟨⟨(R u79 Z544 79),Z4264,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1400,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1400,Z1400⟩,⟨Z2364,Z7126,Z2364,Z2364⟩,Z3220⟩,⟨⟨Z682,(R Z4716 u112 112),Z682,Z682⟩,⟨Z1530,Z6276,Z1530,Z1530⟩,⟨(R u113 Z2634 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z950,Z5071,Z950,Z950⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6702,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2943 113),Z7693,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,(R (R Z5393 u103 103) u112 112),Z1171,Z1171⟩,⟨Z2212,(R (R Z6953 u24 24) u88 88),Z2212,Z2212⟩,Z3113⟩,⟨⟨Z585,(R (R Z4379 u26 26) u90 90),Z585,Z585⟩,⟨Z1428,(R Z5751 u120 120),Z1428,Z1428⟩,⟨(R Z2476 u40 40),Z7162,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3245 63)⟩,⟨⟨Z710,(R Z4782 u72 72),Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2683 100),(R (R Z7517 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3439⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3758,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u82 Z998 82),Z5125,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1989,Z6746,Z1989,Z1989⟩,⟨(R Z3012 u106 106),Z7756,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4044 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1277,(R (R Z5510 u26 26) u90 90),Z1277,Z1277⟩,⟨(R u42 Z2258 42),Z7032,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u63 Z3136 63)⟩,⟨⟨Z606,(R (R Z4415 u26 26) u90 90),Z606,Z606⟩,⟨Z1455,Z5992,Z1455,Z1455⟩,⟨(R u113 Z2534 113),Z7352,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z4856 u72 72) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),(R (R Z6394 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2738 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4971 u26 26) u90 90) u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),Z6536,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2806,(R (R Z7566 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1064,(R Z5260 u103 103),Z1064,Z1064⟩,⟨(R u42 Z2140 42),Z6824,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3057 127),Z7852,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4180 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1370,(R (R Z5540 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2344,(R (R Z7093 u24 24) u88 88),Z2344,Z2344⟩,Z3200⟩,⟨⟨(R u79 Z646 79),(R (R Z4640 u103 103) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z6132,Z1504,Z1504⟩,⟨(R u49 Z2595 49),Z7456,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3637,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5034 u103 103),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6628,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7663,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z3864,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u82 Z1119 82),(R (R (R Z5332 u26 26) u90 90) u103 103),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u42 Z2156 42),Z6882,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3097⟩,⟨⟨(R u79 Z555 79),(R (R Z4316 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z1404,Z1404⟩,⟨(R u102 Z2383 102),Z7131,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3224⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨Z1540,(R (R Z6294 u24 24) u88 88),Z1540,Z1540⟩,⟨Z2647,(R (R Z7503 u24 24) u88 88),Z2647,Z2647⟩,Z3392⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z961,(R (R Z5102 u26 26) u90 90),Z961,Z961⟩,⟨(R u102 Z1959 102),(R (R Z6717 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2953 113),Z7718,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3926,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1179 u88 88),(R (R Z5418 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2238,(R (R Z6957 u24 24) u88 88),Z2238,Z2238⟩,Z3117⟩,⟨⟨Z590,(R (R Z4399 u26 26) u90 90),Z590,Z590⟩,⟨Z1438,Z5855,Z1438,Z1438⟩,⟨(R u49 Z2509 49),Z7169,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3250 127)⟩,⟨⟨Z716,(R (R (R Z4813 u26 26) u72 72) u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2693 100),(R (R Z7521 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3456⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3762,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u82 Z1010 82),Z5181,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2083,Z6778,Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),Z7763,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4068 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5518 u26 26) u90 90) u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2278,Z7058,Z2278,Z2278⟩,(R u127 Z3152 127)⟩,⟨⟨Z612,(R (R Z4420 u26 26) u90 90),Z612,Z612⟩,⟨Z1468,Z6028,Z1468,Z1468⟩,⟨Z2541,Z7361,Z2541,Z2541⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6428,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R (R Z4923 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,(R (R Z7555 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,(R (R Z5208 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2121,(R (R Z6795 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z7786,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 Z466 42),Z4104,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1344,(R (R Z5526 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2312,Z7072,Z2312,Z2312⟩,(R u127 Z3164 127)⟩,⟨⟨Z617,(R Z4456 u112 112),Z617,Z617⟩,⟨Z1478,Z6068,Z1478,Z1478⟩,⟨(R u49 Z2547 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3604,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R (R Z4977 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6558,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2823 63),Z7633,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z255,Z3828,Z255,Z255⟩,⟨(R Z1075 u81 81),(R Z5290 u103 103),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2145 42),Z6847,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3080⟩,⟨⟨(R u15 Z519 15),(R Z4224 u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,(R (R (R Z5564 u26 26) u90 90) u103 103),Z1388,Z1388⟩,⟨Z2351,Z7106,Z2351,Z2351⟩,Z3210⟩,⟨⟨(R u79 Z658 79),(R Z4680 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,Z6164,Z1515,Z1515⟩,⟨(R u49 Z2610 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,(R Z5054 u120 120),Z917,Z917⟩,⟨(R Z1894 u38 38),Z6672,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z7679,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3875,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1150 u24 24),(R (R Z5338 u26 26) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2162 42),(R (R Z6918 u24 24) u88 88),(R u42 Z2162 42),(R u42 Z2162 42)⟩,Z3106⟩,⟨⟨Z569,Z4352,Z569,Z569⟩,⟨(R Z1415 u26 26),(R (R Z5586 u26 26) u90 90),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3229⟩,⟨⟨Z697,(R Z4751 u72 72),Z697,Z697⟩,⟨(R Z1548 u90 90),Z6338,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2665,(R (R Z7509 u24 24) u88 88),Z2665,Z2665⟩,Z3415⟩⟩,⟨⟨⟨Z158,Z3722,Z158,Z158⟩,⟨(R Z969 u81 81),(R (R Z5110 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6732,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2965,Z7728,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z3992 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1251,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1251,Z1251⟩,⟨(R u42 Z2245 42),Z6995,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3122⟩,⟨⟨Z599,(R (R (R Z4405 u26 26) u90 90) u112 112),Z599,Z599⟩,⟨(R Z1443 u90 90),(R Z5865 u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3255 127)⟩,⟨⟨Z722,(R (R (R Z4821 u26 26) u72 72) u90 90),Z722,Z722⟩,⟨(R Z1631 u24 24),(R (R Z6382 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R Z4938 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6492,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2778 u38 38),(R (R Z7559 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1051,(R (R (R Z5227 u26 26) u90 90) u103 103),Z1051,Z1051⟩,⟨(R Z2131 u106 106),(R (R Z6802 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3036 63),Z7836,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,⟨Z1351,(R (R Z5530 u26 26) u90 90),Z1351,Z1351⟩,⟨Z2318,(R (R Z7085 u24 24) u88 88),Z2318,Z2318⟩,Z3182⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z6096,Z1495,Z1495⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7406 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z810 u72 72) u112 112),Z5001,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6584,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2850 127),Z7647,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3832,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1086,(R Z5308 u112 112),Z1086,Z1086⟩,⟨(R u42 Z2149 42),Z6870,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3089⟩,⟨⟨(R u15 Z531 15),(R (R Z4257 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1393,Z1393⟩,⟨Z2358,Z7117,Z2358,Z2358⟩,Z3216⟩,⟨⟨Z671,(R Z4700 u120 120),Z671,Z671⟩,⟨(R Z1526 u26 26),Z6256,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2624 113),(R (R Z7496 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,Z5062,Z941,Z941⟩,⟨(R u102 Z1907 102),Z6688,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2930 49),Z7684,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3881,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1155,(R Z5348 u112 112),Z1155,Z1155⟩,⟨Z2203,(R (R Z6948 u24 24) u88 88),Z2203,Z2203⟩,Z3110⟩,⟨⟨Z579,(R (R Z4372 u26 26) u90 90),Z579,Z579⟩,⟨Z1425,(R (R Z5747 u112 112) u120 120),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7159,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3237 63)⟩,⟨⟨Z707,(R (R (R Z4770 u26 26) u72 72) u90 90),Z707,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6354 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u36 36),(R (R Z7513 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3433⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3741,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z980,(R (R Z5114 u26 26) u90 90),Z980,Z980⟩,⟨(R u102 Z1969 102),Z6742,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2987 u26 26),Z7747,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u72 72) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),(R Z5456 u103 103),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2252,Z7022,Z2252,Z2252⟩,(R u63 Z3126 63)⟩,⟨⟨Z603,(R (R (R Z4411 u26 26) u90 90) u120 120),Z603,Z603⟩,⟨Z1447,Z5960,Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),(R (R Z6390 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2727 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z4966 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z6522,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2798 102),(R (R Z7563 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1058,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1058,Z1058⟩,⟨(R u42 Z2137 42),Z6812,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3050 127),Z7845,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4140,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1364,(R (R Z5537 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2328,(R (R Z7090 u24 24) u88 88),Z2328,Z2328⟩,Z3196⟩,⟨⟨(R u15 Z633 15),(R Z4628 u103 103),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1500,(R (R Z6114 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7410 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3632,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z902 82),Z5010,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u100 Z1860 100),Z6608,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2880 u40 40),Z7657,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨(R u82 Z1109 82),(R (R Z5327 u26 26) u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u42 Z2153 42),Z6877,(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3094⟩,⟨⟨(R u79 Z545 79),(R Z4304 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1401,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1401,Z1401⟩,⟨(R u42 Z2367 42),Z7127,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3221⟩,⟨⟨Z688,(R Z4720 u112 112),Z688,Z688⟩,⟨Z1534,Z6280,Z1534,Z1534⟩,⟨(R u113 Z2635 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z951,(R (R Z5074 u26 26) u90 90),Z951,Z951⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6706,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2946 113),Z7695,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3886,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1174,(R Z5404 u112 112),Z1174,Z1174⟩,⟨Z2217,(R (R Z6954 u24 24) u88 88),Z2217,Z2217⟩,Z3114⟩,⟨⟨Z586,(R (R Z4380 u26 26) u90 90),Z586,Z586⟩,⟨Z1429,Z5752,Z1429,Z1429⟩,⟨Z2477,Z7163,Z2477,Z2477⟩,(R u63 Z3247 63)⟩,⟨⟨Z713,(R Z4783 u72 72),Z713,Z713⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6364 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2687 100),(R (R Z7518 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3451⟩⟩,⟨⟨⟨Z181,Z3759,Z181,Z181⟩,⟨(R u82 Z999 82),Z5146,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1990,Z6747,Z1990,Z1990⟩,⟨(R Z3013 u90 90),Z7758,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1280,(R (R (R Z5513 u26 26) u90 90) u103 103),Z1280,Z1280⟩,⟨Z2261,Z7035,Z2261,Z2261⟩,(R u63 Z3137 63)⟩,⟨⟨Z607,(R (R Z4416 u26 26) u90 90),Z607,Z607⟩,⟨Z1456,Z6008,Z1456,Z1456⟩,⟨(R u113 Z2535 113),Z7356,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1657 u88 88),(R (R Z6396 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R (R Z4973 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1817 u103 103),Z6540,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2808 63),Z7573,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨(R Z1070 u81 81),(R Z5264 u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u42 Z2141 42),Z6829,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u127 Z3061 127)⟩,⟨⟨Z512,Z4188,Z512,Z512⟩,⟨Z1371,(R (R Z5541 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2345,(R (R Z7094 u24 24) u88 88),Z2345,Z2345⟩,Z3201⟩,⟨⟨(R u79 Z647 79),(R Z4644 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,Z6136,Z1508,Z1508⟩,⟨(R u49 Z2596 49),Z7480,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5043 u112 112),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u100 Z1868 100),Z6656,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7664,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z292 102),Z3866,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u82 Z1120 82),(R (R Z5334 u26 26) u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u42 Z2157 42),(R (R Z6887 u24 24) u88 88),(R u42 Z2157 42),(R u42 Z2157 42)⟩,Z3099⟩,⟨⟨(R u79 Z556 79),Z4320,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1411,Z1411⟩,⟨Z2384,Z7132,Z2384,Z2384⟩,Z3225⟩,⟨⟨Z692,(R Z4733 u72 72),Z692,Z692⟩,⟨Z1541,(R (R Z6296 u24 24) u88 88),Z1541,Z1541⟩,⟨Z2652,(R (R Z7504 u24 24) u88 88),Z2652,Z2652⟩,Z3394⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R Z964 u81 81),(R (R Z5103 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6719,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2955 113),Z7719,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3950,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1180 u88 88),(R (R Z5419 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2240,(R (R Z6958 u24 24) u88 88),Z2240,Z2240⟩,Z3118⟩,⟨⟨Z591,(R (R Z4400 u26 26) u90 90),Z591,Z591⟩,⟨Z1439,(R Z5858 u112 112),Z1439,Z1439⟩,⟨(R u49 Z2510 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3251 127)⟩,⟨⟨Z718,(R (R (R Z4814 u26 26) u72 72) u90 90),Z718,Z718⟩,⟨Z1606,(R (R Z6372 u24 24) u88 88),Z1606,Z1606⟩,⟨(R Z2695 u120 120),(R (R Z7522 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3458⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3763,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u82 Z1011 82),(R Z5183 u112 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u42 Z2084 42),(R (R Z6779 u24 24) u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7765,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4072,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5519 u26 26) u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u100 Z2288 100),Z7062,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u127 Z3153 127)⟩,⟨⟨Z613,Z4424,Z613,Z613⟩,⟨Z1469,Z6040,Z1469,Z1469⟩,⟨(R u49 Z2542 49),Z7387,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z746 79),(R (R Z4907 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R (R Z7545 u24 24) u88 88),Z2750,Z2750⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4924,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2766,(R (R Z7556 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z211 1),Z3773,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1038,(R (R Z5222 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2122,(R (R Z6796 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z7807,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4108 u112 112),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1345,(R (R Z5527 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2313,(R (R Z7082 u24 24) u88 88),Z2313,Z2313⟩,(R u127 Z3165 127)⟩,⟨⟨Z618,(R Z4460 u120 120),Z618,Z618⟩,⟨Z1479,Z6080,Z1479,Z1479⟩,⟨(R u49 Z2549 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R (R Z4978 u26 26) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6564,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2824 63),Z7641,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z258,Z3829,Z258,Z258⟩,⟨Z1076,(R Z5291 u103 103),Z1076,Z1076⟩,⟨(R u42 Z2146 42),Z6855,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3085⟩,⟨⟨(R u15 Z524 15),(R Z4240 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1389,(R (R (R Z5565 u26 26) u90 90) u103 103),Z1389,Z1389⟩,⟨Z2352,Z7108,Z2352,Z2352⟩,Z3212⟩,⟨⟨(R u79 Z659 79),(R Z4684 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z6168,Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z5056,Z922,Z922⟩,⟨(R Z1896 u38 38),Z6676,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2926 49),Z7680,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3878,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1151 u24 24),(R (R Z5339 u26 26) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,(R (R Z6932 u24 24) u88 88),Z2189,Z2189⟩,Z3107⟩,⟨⟨Z573,(R Z4356 u112 112),Z573,Z573⟩,⟨(R Z1416 u26 26),(R Z5605 u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7141,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3232 63)⟩,⟨⟨Z702,(R (R (R Z4754 u26 26) u72 72) u90 90),Z702,Z702⟩,⟨(R Z1549 u90 90),Z6344,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2670 u36 36),(R (R Z7510 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3417⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3733,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z970,(R (R (R Z5111 u26 26) u90 90) u112 112),Z970,Z970⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6734 u24 24) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u42 Z2968 42),Z7729,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z3993 u26 26) u72 72) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1254,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1254,Z1254⟩,⟨(R u42 Z2246 42),Z6997,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3123⟩,⟨⟨Z600,(R (R (R Z4407 u26 26) u90 90) u112 112),Z600,Z600⟩,⟨(R Z1444 u90 90),(R (R Z5869 u112 112) u120 120),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3256 127)⟩,⟨⟨Z723,(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),Z723,Z723⟩,⟨Z1644,(R (R Z6384 u24 24) u88 88),Z1644,Z1644⟩,⟨(R u49 Z2707 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4944 u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6496,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2787 102),(R (R Z7560 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3795,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1052,(R (R Z5229 u26 26) u90 90),Z1052,Z1052⟩,⟨(R Z2133 u106 106),(R (R Z6803 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z7837,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,(R (R Z4133 u26 26) u90 90),Z496,Z496⟩,⟨Z1355,(R (R Z5531 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2319,(R (R Z7086 u24 24) u88 88),Z2319,Z2319⟩,Z3186⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,Z6100,Z1496,Z1496⟩,⟨(R u113 Z2572 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5006,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6588,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7648,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z271 u38 38),Z3847,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1096,(R Z5309 u112 112),Z1096,Z1096⟩,⟨(R u42 Z2150 42),Z6872,(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3091⟩,⟨⟨(R u79 Z539 79),(R (R Z4259 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1394,(R (R Z5575 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u42 Z2360 42),Z7118,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3218⟩,⟨⟨Z676,Z4708,Z676,Z676⟩,⟨Z1528,Z6260,Z1528,Z1528⟩,⟨(R u113 Z2632 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z948,(R Z5065 u103 103),Z948,Z948⟩,⟨(R Z1923 u103 103),Z6696,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2932 49),Z7685,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,(R Z5369 u112 112),Z1167,Z1167⟩,⟨Z2204,(R (R Z6949 u24 24) u88 88),Z2204,Z2204⟩,Z3111⟩,⟨⟨Z580,(R (R Z4376 u26 26) u90 90),Z580,Z580⟩,⟨Z1426,(R Z5748 u112 112),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7160,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3238 63)⟩,⟨⟨Z708,(R Z4773 u72 72),Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6358 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2681 100),(R (R Z7514 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3434⟩⟩,⟨⟨⟨Z175,Z3746,Z175,Z175⟩,⟨Z990,Z5116,Z990,Z990⟩,⟨(R u102 Z1970 102),Z6743,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2992,Z7754,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),(R Z4028 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,(R (R Z5484 u103 103) u112 112),Z1273,Z1273⟩,⟨(R u42 Z2254 42),Z7026,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u63 Z3127 63)⟩,⟨⟨Z604,(R (R (R Z4412 u26 26) u90 90) u120 120),Z604,Z604⟩,⟨Z1452,(R (R Z5974 u24 24) u88 88),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z7343,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z4851 u72 72) u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),(R (R Z6392 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2731 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R (R Z4967 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),Z6528,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2799 102),(R (R Z7564 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1059,(R (R Z5233 u26 26) u90 90),Z1059,Z1059⟩,⟨(R u42 Z2138 42),Z6813,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3051 127),Z7846,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4172,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1366,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1366,Z1366⟩,⟨Z2342,(R (R Z7091 u24 24) u88 88),Z2342,Z2342⟩,Z3197⟩,⟨⟨(R u15 Z634 15),(R Z4632 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1502,(R (R Z6116 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7429,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z903 82),Z5011,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6612,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7661,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3862,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1110,(R (R Z5328 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u42 Z2154 42),Z6879,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3095⟩,⟨⟨(R u79 Z550 79),(R (R Z4313 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R (R Z5579 u26 26) u90 90),Z1402,Z1402⟩,⟨(R Z2372 u38 38),Z7128,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3222⟩,⟨⟨Z689,(R Z4724 u120 120),Z689,Z689⟩,⟨Z1535,Z6288,Z1535,Z1535⟩,⟨(R u113 Z2636 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z952,(R (R Z5088 u26 26) u90 90),Z952,Z952⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6712,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2947 113),Z7696,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,Z3902,Z354,Z354⟩,⟨(R Z1176 u88 88),Z5406,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2236,(R (R Z6955 u24 24) u88 88),Z2236,Z2236⟩,Z3115⟩,⟨⟨Z587,(R (R (R Z4392 u26 26) u90 90) u103 103),Z587,Z587⟩,⟨Z1430,(R (R Z5833 u103 103) u112 112),Z1430,Z1430⟩,⟨(R Z2478 u40 40),Z7166,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3248 127)⟩,⟨⟨Z714,(R (R (R Z4785 u26 26) u72 72) u90 90),Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6366 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2688,(R (R Z7519 u24 24) u88 88),Z2688,Z2688⟩,Z3452⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3760,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u82 Z1000 82),(R Z5179 u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2001 u40 40),(R (R Z6765 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7759,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4065 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5515 u26 26) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u100 Z2276 100),(R (R Z7054 u24 24) u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3140 63)⟩,⟨⟨Z610,(R (R Z4417 u26 26) u90 90),Z610,Z610⟩,⟨Z1464,Z6012,Z1464,Z1464⟩,⟨(R u113 Z2537 113),Z7357,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3264⟩,⟨⟨(R u79 Z743 79),(R (R Z4890 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R (R Z6398 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R (R Z7541 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R (R Z4974 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6548,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2811 63),Z7591,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R Z1071 u81 81),Z5266,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u42 Z2142 42),Z6837,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z4197 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1375,(R (R (R Z5561 u26 26) u90 90) u103 103),Z1375,Z1375⟩,⟨Z2347,Z7097,Z2347,Z2347⟩,Z3203⟩,⟨⟨(R u79 Z648 79),(R Z4647 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1509,Z6148,Z1509,Z1509⟩,⟨(R u49 Z2597 49),Z7482,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3641,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 (R Z913 u81 81) 82),Z5045,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,⟨Z2912,Z7673,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z293 102),Z3868,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u82 Z1121 82),(R (R Z5335 u26 26) u90 90),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u42 Z2158 42),Z6891,(R u42 Z2158 42),(R u42 Z2158 42)⟩,Z3100⟩,⟨⟨(R u79 Z557 79),Z4324,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1412,Z1412⟩,⟨(R u102 Z2394 102),Z7133,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3226⟩,⟨⟨Z693,(R (R (R Z4737 u26 26) u72 72) u90 90),Z693,Z693⟩,⟨Z1542,Z6312,Z1542,Z1542⟩,⟨Z2654,(R (R Z7506 u24 24) u88 88),Z2654,Z2654⟩,Z3395⟩⟩,⟨⟨⟨Z146,Z3716,Z146,Z146⟩,⟨(R Z965 u81 81),(R (R Z5104 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6721,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2956 113),Z7723,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3976 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5420 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2241,Z6977,Z2241,Z2241⟩,Z3119⟩,⟨⟨Z593,(R (R Z4401 u26 26) u90 90),Z593,Z593⟩,⟨Z1440,(R Z5859 u112 112),Z1440,Z1440⟩,⟨(R u49 Z2514 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3252 127)⟩,⟨⟨Z719,(R (R (R Z4815 u26 26) u72 72) u90 90),Z719,Z719⟩,⟨(R Z1628 u24 24),(R (R Z6378 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,(R (R Z7523 u24 24) u88 88),Z2700,Z2700⟩,Z3460⟩⟩,⟨⟨⟨Z194,Z3764,Z194,Z194⟩,⟨(R u82 Z1012 82),Z5186,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u42 Z2087 42),Z6791,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3018,Z7766,Z3018,Z3018⟩⟩,⟨⟨Z455,Z4076,Z455,Z455⟩,⟨(R Z1287 u81 81),(R (R Z5520 u26 26) u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2291 u106 106) u112 112),Z7063,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u127 Z3154 127)⟩,⟨⟨Z614,(R Z4440 u103 103),Z614,Z614⟩,⟨Z1470,(R (R Z6046 u24 24) u88 88),Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z7390,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z747 79),Z4909,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6444,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R (R Z7552 u24 24) u88 88),Z2753,Z2753⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R Z4933 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,Z6482,Z1712,Z1712⟩,⟨Z2768,(R (R Z7557 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z212 1),Z3774,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1046,(R (R Z5223 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2128,(R (R Z6800 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u63 Z3030 63),Z7833,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4112 u120 120),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1349,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1349,Z1349⟩,⟨Z2315,(R (R Z7083 u24 24) u88 88),Z2315,Z2315⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z619 15),Z4468,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,Z6084,Z1481,Z1481⟩,⟨(R u113 Z2568 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z4989,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1853 100),Z6568,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2826 63),Z7642,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z259,Z3830,Z259,Z259⟩,⟨Z1084,(R Z5299 u112 112),Z1084,Z1084⟩,⟨(R u42 Z2147 42),Z6861,(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3086⟩,⟨⟨(R u15 Z529 15),(R Z4244 u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1390,(R (R Z5572 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u42 Z2354 42),Z7112,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3214⟩,⟨⟨(R u79 Z660 79),Z4692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R (R Z6238 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2622 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z938,(R (R Z5059 u26 26) u90 90),Z938,Z938⟩,⟨(R u102 Z1905 102),Z6684,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2927 49),Z7681,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),Z5340,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,(R (R Z6946 u24 24) u88 88),Z2191,Z2191⟩,Z3108⟩,⟨⟨Z576,(R Z4360 u120 120),Z576,Z576⟩,⟨(R Z1418 u26 26),(R Z5739 u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7150,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3233 63)⟩,⟨⟨Z703,(R Z4757 u72 72),Z703,Z703⟩,⟨(R Z1551 u90 90),(R (R Z6350 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2671 u36 36),(R (R Z7511 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3420⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3735,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z978,(R (R (R Z5112 u26 26) u90 90) u120 120),Z978,Z978⟩,⟨(R u102 Z1967 102),Z6737,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u42 Z2977 42),Z7730,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1256 u26 26),(R (R Z5429 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2248,Z7000,Z2248,Z2248⟩,Z3124⟩,⟨⟨Z601,(R (R (R Z4408 u26 26) u90 90) u112 112),Z601,Z601⟩,⟨Z1445,(R Z5871 u112 112),Z1445,Z1445⟩,⟨(R u113 Z2527 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1645,(R (R Z6386 u24 24) u88 88),Z1645,Z1645⟩,⟨(R u49 Z2717 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R Z4948 u112 112),Z758,Z758⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R u102 Z2789 102),(R (R Z7561 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3797,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1053,(R (R Z5230 u26 26) u90 90),Z1053,Z1053⟩,⟨(R Z2134 u106 106),(R (R Z6804 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),Z7839,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4135 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1356,(R (R (R Z5534 u26 26) u90 90) u103 103),Z1356,Z1356⟩,⟨Z2326,(R (R Z7087 u24 24) u88 88),Z2326,Z2326⟩,Z3194⟩,⟨⟨(R u15 Z630 15),(R Z4500 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,Z6108,Z1497,Z1497⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7408 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5008 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1858 100),Z6596,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2860,Z7651,Z2860,Z2860⟩⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1107 82),(R Z5310 u120 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u42 Z2151 42),Z6873,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3092⟩,⟨⟨(R u79 Z543 79),(R (R Z4260 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1399,(R (R Z5576 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u42 Z2361 42),Z7123,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3219⟩,⟨⟨Z679,(R (R Z4712 u112 112) u120 120),Z679,Z679⟩,⟨Z1529,Z6272,Z1529,Z1529⟩,⟨(R u113 Z2633 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z949,(R Z5069 u112 112),Z949,Z949⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6700,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2940 113),Z7692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1168,(R Z5392 u103 103),Z1168,Z1168⟩,⟨Z2210,(R (R Z6950 u24 24) u88 88),Z2210,Z2210⟩,Z3112⟩,⟨⟨Z581,(R (R Z4377 u26 26) u90 90),Z581,Z581⟩,⟨Z1427,(R Z5749 u112 112),Z1427,Z1427⟩,⟨(R Z2475 u40 40),Z7161,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨Z709,(R (R Z4780 u72 72) u112 112),Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6360 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2682,(R (R Z7516 u24 24) u88 88),Z2682,Z2682⟩,Z3437⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3756,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z991 u18 18) u24 24),Z5121,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z1975 102),Z6744,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3002,Z7755,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4036 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,(R (R Z5509 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u42 Z2255 42),Z7030,(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u63 Z3128 63)⟩,⟨⟨Z605,(R (R Z4413 u26 26) u90 90),Z605,Z605⟩,⟨Z1454,Z5984,Z1454,Z1454⟩,⟨(R u113 Z2532 113),Z7348,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z4855 u72 72) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1655,(R (R Z6393 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u113 Z2733 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R (R Z4968 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),Z6532,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2801 u120 120),(R (R Z7565 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3811,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1063,(R (R Z5234 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u42 Z2139 42),Z6814,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3056 127),Z7848,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4176 u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1369,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1369,Z1369⟩,⟨Z2343,(R (R Z7092 u24 24) u88 88),Z2343,Z2343⟩,Z3198⟩,⟨⟨(R u79 Z645 79),(R (R Z4636 u103 103) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z6124,Z1503,Z1503⟩,⟨Z2594,Z7431,Z2594,Z2594⟩,Z3319⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3635,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z906 82),(R (R Z5032 u103 103) u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6616,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7662,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1112,(R (R Z5329 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u42 Z2155 42),Z6880,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3096⟩,⟨⟨(R u79 Z551 79),(R (R Z4315 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R (R Z5580 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u102 Z2382 102),Z7129,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3223⟩,⟨⟨Z690,(R Z4728 u120 120),Z690,Z690⟩,⟨Z1536,Z6292,Z1536,Z1536⟩,⟨Z2645,(R (R Z7502 u24 24) u88 88),Z2645,Z2645⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z960,Z5097,Z960,Z960⟩,⟨(R u102 Z1955 102),Z6715,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2952 113),Z7703,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,(R (R Z3918 u26 26) u90 90),Z364,Z364⟩,⟨(R Z1177 u88 88),(R Z5413 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2237,(R (R Z6956 u24 24) u88 88),Z2237,Z2237⟩,Z3116⟩,⟨⟨Z588,(R (R Z4397 u26 26) u90 90),Z588,Z588⟩,⟨Z1437,(R Z5853 u112 112),Z1437,Z1437⟩,⟨(R Z2479 u40 40),Z7167,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3249 127)⟩,⟨⟨Z715,(R (R (R Z4799 u26 26) u72 72) u90 90),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6368 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2689 100),(R (R Z7520 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3455⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3761,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1006,(R Z5180 u120 120),Z1006,Z1006⟩,⟨(R Z2002 u40 40),Z6768,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7762,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4067 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5517 u26 26) u90 90) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u100 Z2277 100),Z7057,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u127 Z3151 127)⟩,⟨⟨Z611,(R (R Z4419 u26 26) u90 90),Z611,Z611⟩,⟨Z1465,Z6016,Z1465,Z1465⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7360,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z744 79),(R Z4892 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6400 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3595,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z766 15),(R (R (R Z4975 u26 26) u90 90) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1846 100),Z6552,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2814 63),Z7622,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z249,Z3823,Z249,Z249⟩,⟨(R Z1072 u81 81),Z5267,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u42 Z2143 42),Z6842,(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z4199 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1376,(R (R (R (R Z5562 u26 26) u90 90) u103 103) u112 112),Z1376,Z1376⟩,⟨Z2348,Z7099,Z2348,Z2348⟩,Z3208⟩,⟨⟨(R u79 Z656 79),(R Z4648 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z6152,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z7485,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3326⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5051 u112 112) u120 120),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1885,Z6668,Z1885,Z1885⟩,⟨(R u49 Z2917 49),Z7674,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1126 u88 88),(R (R (R Z5336 u26 26) u90 90) u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u42 Z2159 42),Z6895,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3101⟩,⟨⟨Z565,(R Z4340 u103 103),Z565,Z565⟩,⟨Z1413,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1413,Z1413⟩,⟨(R (R Z2397 u106 106) u112 112),Z7134,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3227⟩,⟨⟨Z694,(R Z4740 u72 72),Z694,Z694⟩,⟨Z1546,Z6328,Z1546,Z1546⟩,⟨Z2658,(R (R Z7507 u24 24) u88 88),Z2658,Z2658⟩,Z3397⟩⟩,⟨⟨⟨Z147,Z3718,Z147,Z147⟩,⟨(R Z966 u81 81),(R (R (R Z5107 u26 26) u90 90) u103 103),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6729,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2958 113),Z7725,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3980 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1247,(R (R Z5425 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2242,Z6979,Z2242,Z2242⟩,Z3120⟩,⟨⟨Z594,(R (R Z4403 u26 26) u90 90),Z594,Z594⟩,⟨(R Z1441 u90 90),Z5862,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2515 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3253 127)⟩,⟨⟨Z720,(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),Z720,Z720⟩,⟨Z1629,(R (R Z6380 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u49 Z2701 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3765,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1021 u88 88),(R Z5189 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2089 42),(R (R Z6793 u24 24) u88 88),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3019 63),Z7767,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,(R Z4092 u103 103),Z459,Z459⟩,⟨Z1341,(R (R Z5521 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2295,Z7067,Z2295,Z2295⟩,(R u127 Z3162 127)⟩,⟨⟨Z615,Z4448,Z615,Z615⟩,⟨Z1471,(R (R Z6048 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z7391,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z748 79),Z4910,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6456,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,(R (R Z7553 u24 24) u88 88),Z2755,Z2755⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32987 ok32987)
