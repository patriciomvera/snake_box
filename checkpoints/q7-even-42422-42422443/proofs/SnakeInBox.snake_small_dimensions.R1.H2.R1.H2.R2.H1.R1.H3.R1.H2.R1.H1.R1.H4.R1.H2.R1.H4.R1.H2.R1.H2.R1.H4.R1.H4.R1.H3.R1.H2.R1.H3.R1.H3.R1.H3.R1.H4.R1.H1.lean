import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s34697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 111060607123476) (lf 57349)) (node (lf 121506840682637) (lf 702645112269930520) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 112158239719488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345474265) (lf 882810542942093372) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9740205143286557491204) (lf 3342663) (lf 8117477209723059650596) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 963853891194765336) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 113257214541902) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282160193960349040712) (lf 1004423677276291154) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 3539313) (lf 8560136024794692288562) (lf 1204243)) (node (lf 63225878437907) (lf 1134992876326518812) (lf 63225878437907) (lf 63225878437907)) (node (lf 48933972254741) (lf 1004393985764278284) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 111059801817096) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210760) (lf 83567178874896) (lf 8560181066288524214332) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 138546787516462) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 1004423674189283364) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 8707745985290935238668) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1204363) (lf 3326245) (lf 6936723459416915230756) (lf 1204363)) (node (lf 778267) (lf 7379517368183718068248) (lf 778267) (lf 778267)) (node (lf 48933166964805) (lf 1135030259721961536) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 1062972120223285308) (lf 942187) (lf 942187))) (node (node (lf 5033385995) (lf 3391829) (lf 6936777503711955402790) (lf 5033385995)) (node (lf 1351817) (lf 819740898383806492) (lf 1351817) (lf 1351817)) (node (lf 130306960629957) (lf 138546787516500) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3506559) (lf 8707854092572713254962) (lf 14161436819)) (node (lf 4094107685) (lf 102258876825646) (lf 4094107685) (lf 4094107685)) (node (lf 118211661586583) (lf 1004421473555382284) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 8117234002149041668108) (lf 16577880247) (lf 16577880247))) (node (node (lf 119309428072601) (lf 85769960259600) (lf 8117459212916736180292) (lf 119309428072601)) (node (lf 4362575901) (lf 7600977392753112088630) (lf 4362575901) (lf 4362575901)) (node (lf 51133398294557) (lf 1004421475300212774) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 8707854071681992327180) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 97867541135396) (lf 10000343173)) (node (lf 1564815) (lf 83568521379864) (lf 1564815) (lf 1564815)) (node (lf 128107668906181) (lf 8043744296414825070664) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 13289119814) (lf 7315726437) (lf 7315726437))) (node (node (lf 42332338626565) (lf 3244381) (lf 111061815083046) (lf 42332338626565)) (node (lf 1053944578863022218) (lf 963856087936139292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 1004384089891045384) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590605) (lf 6789167505832317108232) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83572884127876) (lf 1008895937198424092) (lf 8117450199120411656248) (lf 83572884127876)) (node (lf 101717107957927) (lf 8053588014) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 12819005460) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615707) (lf 8117315066942334484492) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 1135009369000722448) (lf 8117540277710028996676) (lf 10537361547)) (node (lf 1564855) (lf 918836583665762362) (lf 1564855) (lf 1564855)) (node (lf 105181121531399715726917660) (lf 882810542271004722) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8657838145) (lf 91269397528596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 8560136017098110894116) (lf 10134560903)) (node (lf 15100813465) (lf 8043699234030272217112) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385788735498) (lf 112157702914124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986815079) (lf 14966997074) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140973575) (lf 3178857) (lf 111062083518506) (lf 1140973575)) (node (lf 1941645) (lf 918820091528314908) (lf 1941645) (lf 1941645)) (node (lf 120410953375891) (lf 909832137216704520) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200723052) (lf 7231970428395444469768) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12282159239) (lf 8053588003) (lf 7969939296925250109496) (lf 12282159239)) (node (lf 66524279136281) (lf 1135020364117164078) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509721) (lf 1004406082002976804) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 7969822179145682452492) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 112158239719440) (lf 8707809069770579001418) (lf 51129237020685)) (node (lf 46734412161093) (lf 1008908579166224442) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232406172) (lf 860290895269298232) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3326217) (lf 7231970434992514236436) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548869) (lf 3490077) (lf 120956211920916) (lf 548869)) (node (lf 121508719730829) (lf 837753097467314200) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393167559) (lf 119852807913536) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976714764448) (lf 1004413780195098684) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13490004103) (lf 3260747) (lf 120957285662756) (lf 13490004103)) (node (lf 15503646887) (lf 1008889887468552216) (lf 15503646887) (lf 15503646887)) (node (lf 51132458688525) (lf 981902372551442516) (lf 51132458688525) (lf 51132458688525)) (node (lf 15638241481) (lf 6051162634893771505672) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570207763) (lf 3449251) (lf 7969876243231931924530) (lf 5570207763)) (node (lf 133603213598867) (lf 8265123215508996046876) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544200349672429617172) (lf 1004403881369075724) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1982692) (lf 129751499767816) (lf 1982692) (lf 1982692))) (node (node (lf 119307280507029) (lf 981868287690473488) (lf 115461338054716) (lf 119307280507029)) (node (lf 7010609527555859234970) (lf 900819985864589366) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 1004396186532397094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 7969903243938975268876) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3309863) (lf 7969741127546529169444) (lf 1089541)) (node (lf 1319067) (lf 7896026202248525037592) (lf 1319067) (lf 1319067)) (node (lf 48933166964745) (lf 918844280784126024) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 13154902084) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3408215) (lf 8707664934791293583398) (lf 11476770955)) (node (lf 15637717129) (lf 819740902141902876) (lf 15637717129) (lf 15637717129)) (node (lf 1062970472097464516) (lf 1008926171352268890) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 7969660047360073564168) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 918817891967852568) (lf 7453331383668640809016) (lf 46731190509587)) (node (lf 11363464596172407341076) (lf 102260219002926) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9076798002144061571222) (lf 1062972117002059788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 6789140486433576091660) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7969822190145161576596) (lf 112155286683664) (lf 7969903274725300846660) (lf 7969822190145161576596)) (node (lf 11658900736126696767516) (lf 918834387058524214) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 53332555767885) (lf 860288695306485802) (lf 53332555767885) (lf 53332555767885)) (node (lf 1958079) (lf 6789140490831622602772) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 7231952429390097743908) (lf 13221601413)) (node (lf 2214830105) (lf 83570400428056) (lf 2214830105) (lf 2214830105)) (node (lf 1044953874296258756) (lf 8265123239698251857992) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315693605) (lf 1004421477447696454) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 129753513033766) (lf 9887797112474035109892)) (node (lf 1941675) (lf 85769960554524) (lf 1941675) (lf 1941675)) (node (lf 1071978770998018190) (lf 860280996443275272) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135037413930598604) (lf 8560054936911655288840) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1677910023) (lf 4496818222) (lf 8560181064089500958776) (lf 1677910023)) (node (lf 135801968418967) (lf 981894675969933358) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332377) (lf 990896931314827284) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255266907) (lf 6936777489418304241676) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111123) (lf 123151745286160) (lf 8707854102468317904964) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 102262634971194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053766861) (lf 1004411580500721714) (lf 139103053766861) (lf 139103053766861)) (node (lf 3187075) (lf 7305712375291212873748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 107763145932836) (lf 13355835527)) (node (lf 352291) (lf 9298077831044803428376) (lf 352291) (lf 352291)) (node (lf 129207314784459) (lf 8265105227498765598796) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040927463) (lf 14765514844) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3342697) (lf 129753781469226) (lf 5301985295)) (node (lf 1062952877562298508) (lf 918820093407363100) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 981902380672499858) (lf 945860934235734024) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 8560136001704948105224) (lf 7986896947) (lf 7986896947))) (node (node (lf 13745439023113) (lf 112155823800355) (lf 8707836081472738623544) (lf 13745439023113)) (node (lf 66524816023577) (lf 7516880942) (lf 66524816023577) (lf 66524816023577)) (node (lf 1008925627905540248) (lf 1004411579561197604) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020102025499227422780) (lf 7231970430594467725324) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127537679366701088780) (lf 8053751824) (lf 129756465823826) (lf 85837127537679366701088780)) (node (lf 97926681115941660810297348) (lf 963880277192015936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778327) (lf 1004413779926663224) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 8117513229723985657876) (lf 77978150488493595035746308)) (node (lf 8117414157133615939724) (lf 83568521232408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118210990497927) (lf 138546787287104) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 945860937725395004) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3408207) (lf 8707809048879858073636) (lf 13490135177)) (node (lf 11208532105) (lf 1134990677303558168) (lf 11208532105) (lf 11208532105)) (node (lf 59928551661581) (lf 1008926169741606996) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255283307) (lf 7231754255613330292744) (lf 8255283307) (lf 8255283307))) (node (node (lf 10134659219) (lf 3219847) (lf 8560181060790966075442) (lf 10134659219)) (node (lf 1089973376418857106) (lf 9298167905236374257692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 47834326425623) (lf 1004410478438940684) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147507) (lf 8707908112678497615880) (lf 8121147507) (lf 8121147507))) (node (node (lf 88520954912905) (lf 85764994203664) (lf 129754989428796) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 1008906378532094006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 882796792805621798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 118756651761676) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 7231889378995314442276) (lf 4630585349)) (node (lf 1826977) (lf 837753097870065688) (lf 1826977) (lf 1826977)) (node (lf 57729259970569) (lf 918844282663174216) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3178841) (lf 103365233573926) (lf 11476885643)) (node (lf 1044936279761125512) (lf 837755298235498524) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8707854107422429315212) (lf 122606687084582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930661) (lf 7231862342004387381256) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5704458261) (lf 85766202220572) (lf 8117414170323392626744) (lf 5704458261)) (node (lf 1387141674337337364) (lf 102262634922030) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 53332287348821) (lf 860285395295158292) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872528070710259417176) (lf 7453223273088327909388) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1269787) (lf 138546786975760) (lf 118760409858116) (lf 1269787)) (node (lf 16980091037) (lf 981884780365381686) (lf 16980091037) (lf 16980091037)) (node (lf 53332555702301) (lf 1004413778987139114) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067569) (lf 90169885884436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 8117396144929766834212) (lf 7231862348606289805445)) (node (lf 2214797329) (lf 900803493995544600) (lf 2214797329) (lf 2214797329)) (node (lf 1044953874296258696) (lf 109959216758856) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241477) (lf 13556768842) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758472331) (lf 3490145) (lf 7453313361573549899818) (lf 13758472331)) (node (lf 12684976269) (lf 900805693018800156) (lf 12684976269) (lf 12684976269)) (node (lf 63227757764691) (lf 1004403881100640264) (lf 63227757764691) (lf 63227757764691)) (node (lf 7449731119) (lf 7969795155348894924808) (lf 7449731119) (lf 7449731119))) (node (node (lf 3691175943) (lf 123151745310766) (lf 8117477220718175928376) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 1135017065582231598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1004393987374891044) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599019) (lf 8117369110137863028748) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 109956800512016) (lf 129755660517446) (lf 8043618171440365453450)) (node (lf 581699) (lf 918836584202731578) (lf 581699) (lf 581699)) (node (lf 123709890863261) (lf 14966734898) (lf 123709890863261) (lf 123709890863261)) (node (lf 3285391) (lf 8560090972305744085012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 8560172045895129923620) (lf 7305658333200028598407)) (node (lf 1400995) (lf 963853888913047576) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 9298140910026889052236) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 15570108511) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3342701) (lf 101167015591986) (lf 9346855575561)) (node (lf 11142328850567594852366) (lf 7896134290838605381660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076883) (lf 1004423672310235144) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023667) (lf 7969876220142187741192) (lf 2023667) (lf 2023667))) (node (node (lf 31337759285257) (lf 123156241842260) (lf 7453367414664683094076) (lf 31337759285257)) (node (lf 1531963) (lf 117655797940270) (lf 1531963) (lf 1531963)) (node (lf 123159866572952) (lf 11006631972) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980598973) (lf 7969840193544191967244) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736230924) (lf 6715317487938654404632) (lf 127558113624156) (lf 85837127663781805736230924)) (node (lf 1026932878649893058) (lf 109959216431168) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827031) (lf 14966784056) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 7969876226739257507860) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 8707836061681529323540) (lf 1335429)) (node (lf 270359) (lf 83570400280600) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 119854821228608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876647) (lf 990896933999181884) (lf 876647) (lf 876647))) (node (node (lf 1812045835) (lf 3162451) (lf 8707854084876131860516) (lf 1812045835)) (node (lf 12416508041) (lf 85767544487964) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 123152819290196) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 8559919828922833928200) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013723795) (lf 3539325) (lf 127555295051826) (lf 12013723795)) (node (lf 3825623061) (lf 100061195714606) (lf 3825623061) (lf 3825623061)) (node (lf 135804250415315) (lf 12818939916) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 7231790286609372577804) (lf 7986896983) (lf 7986896983))) (node (node (lf 119307280490633) (lf 918820090991050768) (lf 8560262131081817030716) (lf 119307280490633)) (node (lf 68723839311931) (lf 7527172402059630149686) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 12819152934) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 8707809035685718540300) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 8707628904894762926116) (lf 2483200005)) (node (lf 1826971) (lf 9297996766251510611992) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 981894675970031688) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 1044942872669577284) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3391835) (lf 107763280150566) (lf 1155085)) (node (lf 10994736881380117200906) (lf 9297996768450533867548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920488879339913230) (lf 122610042732607) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788191944845590604) (lf 8117306057544056471560) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86321931657349) (lf 85767544397852) (lf 7453367412465659838520) (lf 86321931657349)) (node (lf 65424633258023) (lf 5637668910) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 1004406080929234964) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445145505848) (lf 8707601870102859120652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959644179) (lf 102258876825616) (lf 7969939303522319876164) (lf 3959644179)) (node (lf 516155) (lf 963870383869182006) (lf 516155) (lf 516155)) (node (lf 68725718556701) (lf 860288695843356722) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 8560027921910960783380) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 7305757420083579682852) (lf 2617319431)) (node (lf 6509830161) (lf 900803496411463704) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385855918146) (lf 927853681478058060) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1876133) (lf 1004423676739420234) (lf 1876133) (lf 1876133))) (node (node (lf 13758603405) (lf 3195235) (lf 7305793452179133595690) (lf 13758603405)) (node (lf 1351821) (lf 900805694897848348) (lf 1351821) (lf 1351821)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 7231952413996934955016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282175639) (lf 109955995140131) (lf 118759604551736) (lf 12282175639)) (node (lf 3825655833) (lf 112158239719470) (lf 3825655833) (lf 3825655833)) (node (lf 103972048137830297584173128) (lf 1004400584444756004) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846315707) (lf 7231952416195958210572) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069837) (lf 927853678659469328) (lf 118760812511306) (lf 51129237069837)) (node (lf 1630403) (lf 102262098264122) (lf 1630403) (lf 1630403)) (node (lf 1008927827197264028) (lf 990896933328093234) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178761) (lf 101165002326036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133315338245) (lf 3211591) (lf 8117459195324550135844) (lf 40133315338245)) (node (lf 1351813) (lf 83570937462808) (lf 1351813) (lf 1351813)) (node (lf 8634004080183119200394) (lf 112158240014412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 15839518828) (lf 1908841) (lf 1908841))) (node (node (lf 1224988445433233416) (lf 3441009) (lf 7305757427780161077298) (lf 1224988445433233416)) (node (lf 3959873587) (lf 981870486714220572) (lf 3959873587) (lf 3959873587)) (node (lf 51132995624981) (lf 860268902083624972) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 108860778528776) (lf 16577880275) (lf 16577880275))) (node (node (lf 48930482233353) (lf 1008926174237950042) (lf 8117450201319434911804) (lf 48930482233353)) (node (lf 67623924949019) (lf 123152819290158) (lf 67623924949019) (lf 67623924949019)) (node (lf 104575551798932480008470554) (lf 1004418176631062564) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980484317) (lf 107761535320076) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506572230797) (lf 7526974227183351070744) (lf 8707854113463434182744) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 963882476215304256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738600517664) (lf 990896933730746424) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375385) (lf 108861583835156) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 8707773011286746021908) (lf 90117)) (node (lf 103914386137229) (lf 702645112806801432) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 1135019264605519936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 1004410481660166204) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9740205143287027277828) (lf 3162443) (lf 8707773020082839044132) (lf 9740205143287027277828)) (node (lf 10847144907794593103878) (lf 8265123213309972791320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710789) (lf 113257751412814) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757368004680) (lf 1044950569250971730) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1543675923) (lf 3252619) (lf 8707709977384637136946) (lf 1543675923)) (node (lf 102816619585683) (lf 8043744272225569259548) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 860285394758287372) (lf 51132995510293) (lf 51132995510293)) (node (lf 16913416420) (lf 118756383326216) (lf 16913416420) (lf 16913416420))) (node (node (lf 84628054252200188107194376) (lf 918817891967762448) (lf 111063291478076) (lf 84628054252200188107194376)) (node (lf 103916399648923) (lf 138546787581998) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 1044940127917113380) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 108861046964236) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7231871364596804927524) (lf 1335435)) (node (lf 188431) (lf 7527091320773662916632) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 8053981248) (lf 57729259987013) (lf 57729259987013)) (node (lf 876611) (lf 1004411581708681284) (lf 876611) (lf 876611))) (node (node (lf 5033517067) (lf 3424597) (lf 7231925408891845099558) (lf 5033517067)) (node (lf 1908901) (lf 7379517370382741323804) (lf 1908901) (lf 1908901)) (node (lf 121509793800333) (lf 8265123247394833252438) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 7305577260705321746440) (lf 16846250187) (lf 16846250187))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8707908135768241799218) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 900822184887795758) (lf 4094107669) (lf 4094107669)) (node (lf 135804116066455) (lf 1004423672578670604) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 8559955859918876213260) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007049) (lf 1134992876326060048) (lf 8560181070686570725444) (lf 119309428007049)) (node (lf 8389140541) (lf 918834385179476022) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605901) (lf 1004423674323501094) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 8707908114877520871436) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 7969795170742057713700) (lf 11074084997)) (node (lf 1826959) (lf 963853888912883736) (lf 1826959) (lf 1826959)) (node (lf 119310502109321) (lf 8265105225299742343240) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258181) (lf 13288333382) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3277149) (lf 8707773021182350671910) (lf 42333143965709)) (node (lf 1400997) (lf 981870486714056732) (lf 1400997) (lf 1400997)) (node (lf 1071978770998051014) (lf 860277697908342792) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484325) (lf 7231889363602151653384) (lf 16980484325) (lf 16980484325))) (node (node (lf 85771907383428) (lf 85769960316956) (lf 8560172056890246201400) (lf 85771907383428)) (node (lf 101717107957911) (lf 138546787123246) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 9932890132) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 8707610877302113878028) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 109955995140112) (lf 8560262135479863541828) (lf 12550643867)) (node (lf 70922862567481) (lf 102260219052090) (lf 70922862567481) (lf 70922862567481)) (node (lf 123709890977997) (lf 882803389875388466) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050849) (lf 7969741118750436147220) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 8707709969688055742500) (lf 11208302727)) (node (lf 123156108116120) (lf 8265060162915189489688) (lf 123156108116120) (lf 123156108116120)) (node (lf 120410416455883) (lf 112158239785036) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047274567) (lf 14497079384) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154255887) (lf 3211625) (lf 8707773023381373927466) (lf 3154255887)) (node (lf 12684927117) (lf 7896125283639350624284) (lf 12684927117) (lf 12684927117)) (node (lf 133605092909203) (lf 12818907144) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723048) (lf 7305757404690416893960) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14429642887) (lf 8053612608) (lf 8117513249515194957880) (lf 14429642887)) (node (lf 4362543129) (lf 117653516222510) (lf 4362543129) (lf 4362543129)) (node (lf 119311441666201) (lf 882810541331480612) (lf 119311441666201) (lf 119311441666201)) (node (lf 68726792364093) (lf 8117396131735627300876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 117653516222480) (lf 8707836091368343273546) (lf 51131384569877)) (node (lf 97926681115943860034904130) (lf 9298167921729048674362) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826911) (lf 1004406083345154104) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 103364025614356) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 127553281785876) (lf 90119)) (node (lf 6936696433977169445004) (lf 83567179055128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486189767) (lf 123151745450048) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746397716005191840) (lf 12819333180) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 10268778629) (lf 3293515) (lf 127554355527716) (lf 10268778629)) (node (lf 1035927981061849222) (lf 9298167903037351002136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 1008923970718318676) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 6567671468958578475016) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3422740499) (lf 3506553) (lf 8560172053591711318066) (lf 3422740499)) (node (lf 837769598262853778) (lf 9298140883638609985564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 860290892316508172) (lf 1761367) (lf 1761367)) (node (lf 16913416420) (lf 7969939270536971042824) (lf 16913416420) (lf 16913416420))) (node (node (lf 101715094462601) (lf 1008889885857349648) (lf 118759872987196) (lf 101715094462601)) (node (lf 9224227824150620029098) (lf 918834384642506806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 8117477196528920117260) (lf 974959) (lf 974959)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8117315080136474017828) (lf 872488965)) (node (lf 1319063) (lf 8264961083723387158552) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 7896125307828606435400) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 13154115652) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3424599) (lf 6936804525309719674918) (lf 13624254603)) (node (lf 1515657) (lf 837755296893321244) (lf 1515657) (lf 1515657)) (node (lf 990904631520952460) (lf 9298167939321234718810) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941613) (lf 8117233999950018412552) (lf 1941613) (lf 1941613))) (node (node (lf 5704425491) (lf 918817891968114712) (lf 103366441533496) (lf 5704425491)) (node (lf 1387141674337452068) (lf 981886979388424238) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 9076798002144061472918) (lf 860277698713649172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621024345) (lf 6936714439023520940044) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7969822186296669536392) (lf 5637521424) (lf 8117477227315245695044) (lf 7969822186296669536392)) (node (lf 12685107357) (lf 918834387595395126) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057749) (lf 828755796300333098) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 6936714443421567451156) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 101166076067876) (lf 11074183301)) (node (lf 2214830097) (lf 83570937298968) (lf 2214830097) (lf 2214830097)) (node (lf 972888033719779464) (lf 981894677446475848) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6778560549) (lf 1004423676470984774) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474236461060) (lf 3408225) (lf 8707854085975643488294) (lf 9887797112474236461060)) (node (lf 12684976293) (lf 1134992876326354972) (lf 12684976293) (lf 12684976293)) (node (lf 8781650092016033906830) (lf 860285394489851912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 7231925392399170682888) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 5637521443) (lf 111063023042616) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 1008916274136809518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 1004423673115541524) (lf 66526426865737) (lf 66526426865737)) (node (lf 8255266875) (lf 7231925394598193938444) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627467) (lf 8053587984) (lf 8707908145663846449220) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 1135009369000771642) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510733389981) (lf 909832140035276850) (lf 121510733389981) (lf 121510733389981)) (node (lf 3195139) (lf 7453286327881157722132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 7748515306650433257508) (lf 11208417415)) (node (lf 417827) (lf 927825091759816728) (lf 417827) (lf 417827)) (node (lf 120410282221707) (lf 963882478497087564) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577798375) (lf 14764728412) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706443) (lf 3178861) (lf 6936804531906789441586) (lf 13892706443)) (node (lf 25841409253391) (lf 918820093944234012) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1004418174752014344) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332435) (lf 7305793433487435923464) (lf 8255332435) (lf 8255332435))) (node (node (lf 31337759301641) (lf 112161125466188) (lf 8707854095871248138296) (lf 31337759301641)) (node (lf 11511308769138242404376) (lf 8053751854) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 123159866687640) (lf 909832139095752740) (lf 123159866687640) (lf 123159866687640)) (node (lf 114852675792889672121417788) (lf 7453331359479384997900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1008926169741606928) (lf 120960775323736) (lf 85837127663781805736280084)) (node (lf 97926681115943859833552900) (lf 981894675969933376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 12348547128) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 7453367392674450538516) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 8560235087493820203028) (lf 1106053)) (node (lf 8117414155484147122316) (lf 963853888912736280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393151111) (lf 1008923970718318656) (lf 118211393151111) (lf 118211393151111)) (node (lf 876645) (lf 1004418178241675324) (lf 876645) (lf 876645))) (node (node (lf 900803497552822404) (lf 3457359) (lf 8117540260117842952228) (lf 900803497552822404)) (node (lf 1515687) (lf 837755296490569756) (lf 1515687) (lf 1515687)) (node (lf 59929625468941) (lf 119854284357716) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742795) (lf 7305541231908302716936) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403094675) (lf 3375485) (lf 115460666966066) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 85769960947740) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 1004411577950584844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349909) (lf 837755296490422288) (lf 7969939299124273365052) (lf 101715631349909)) (node (lf 1548349) (lf 100063074844726) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 120955675049996) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 7305676355290286866468) (lf 1409392645)) (node (lf 1269911) (lf 7527109335172172431384) (lf 1269911) (lf 1269911)) (node (lf 57730333745161) (lf 918844283200045128) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990887) (lf 1004421477313478724) (lf 1990887) (lf 1990887))) (node (node (lf 13624369291) (lf 3211609) (lf 7969840207837843128358) (lf 13624369291)) (node (lf 1400875) (lf 8264979100320919928860) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 122608834625599) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930637) (lf 7305649318299359805448) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5704491029) (lf 85766403784732) (lf 8560136028093227171896) (lf 5704491029)) (node (lf 1499191) (lf 1135009369000722478) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1004400583371014164) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070710259417144) (lf 90169349013516) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 100059853537296) (lf 120959433146436) (lf 1946378259)) (node (lf 138551150198940) (lf 1008906378532257846) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725987057693) (lf 12819185706) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 7748371182666264117268) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3440955) (lf 8560118002699601379364) (lf 1105927)) (node (lf 4362346521) (lf 7896107267041817853976) (lf 4362346521) (lf 4362346521)) (node (lf 1044953874296242312) (lf 1135017065582559304) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941733) (lf 14966931530) (lf 1941733) (lf 1941733))) (node (node (lf 10537246853) (lf 3514795) (lf 101166478721066) (lf 10537246853)) (node (lf 15906349227) (lf 7896107269240841109532) (lf 15906349227) (lf 15906349227)) (node (lf 63228026200147) (lf 860290892048072712) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943823) (lf 8560090965708674318344) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838921751) (lf 8053440547) (lf 8560199078488010473528) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 112155823800366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 860280998322323492) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599003) (lf 8560090967907697573900) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1008916274136809488) (lf 8560262136579375169606) (lf 1286173)) (node (lf 614467) (lf 8265060181606887161914) (lf 614467) (lf 614467)) (node (lf 139103322218653) (lf 945860937054306354) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 8707664924895688933396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8707745998485074772004) (lf 1122313)) (node (lf 1466531) (lf 981868287690965016) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 1008918474234003532) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781959) (lf 15571083368) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143082815497) (lf 3285391) (lf 7748461271151486107698) (lf 18143082815497)) (node (lf 11142328850567594819598) (lf 8043708243428550230044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369477) (lf 1044940126038065160) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056435) (lf 8117450172732132589576) (lf 2056435) (lf 2056435))) (node (node (lf 48929945329673) (lf 7516880931) (lf 107764756545596) (lf 48929945329673)) (node (lf 33539064487979) (lf 1135024762163740718) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 14966620196) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 8707709956493916209164) (lf 17249050861) (lf 17249050861))) (node (node (lf 86322065875085) (lf 6862891440528599253016) (lf 129757136912476) (lf 86322065875085)) (node (lf 918844288368394372) (lf 1135017065582231616) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827023) (lf 1004418177973239864) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 8117450179329202356244) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 8560280123490093989908) (lf 1138823)) (node (lf 270351) (lf 83570937151512) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 1135026961187029056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 1004423675799896124) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3195219) (lf 8707908128071660404772) (lf 2885787659)) (node (lf 15637880999) (lf 1008892084880785436) (lf 15637880999) (lf 15637880999)) (node (lf 130306960629963) (lf 123153356161108) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3359103) (lf 129754318340146) (lf 14161207443)) (node (lf 4094058533) (lf 963870381587218478) (lf 4094058533) (lf 4094058533)) (node (lf 135804250415303) (lf 9396019212) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 7453151215494289850380) (lf 7986896951) (lf 7986896951))) (node (node (lf 119309428007061) (lf 85767544340496) (lf 8707836083671761879100) (lf 119309428007061)) (node (lf 4094124061) (lf 900819986669961270) (lf 4094124061) (lf 4094124061)) (node (lf 53332555816989) (lf 11140849702) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 8117540246923703418892) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 6789203550022498926628) (lf 4630683653)) (node (lf 1237135) (lf 900803493190172696) (lf 1237135) (lf 1237135)) (node (lf 128107668906183) (lf 1008916274136907848) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990819) (lf 1062972120760156228) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559947) (lf 3440987) (lf 7969876236634862157862) (lf 15944059559947)) (node (lf 12550758539) (lf 900805692213428252) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 860264503768612872) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358860) (lf 8560027915313891016712) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 702645114753925252) (lf 89620667334684) (lf 107764488110136) (lf 702645114753925252)) (node (lf 93696104730989123407855654) (lf 117653516058670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1004411578487455764) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070709319761976) (lf 6567788564747913576460) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6107389979) (lf 900822184887795728) (lf 8117513256112264724548) (lf 6107389979)) (node (lf 516151) (lf 1008906380142968886) (lf 516151) (lf 516151)) (node (lf 68725718491165) (lf 1004403883919212594) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 8707601874500905631764) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 103365099356196) (lf 4764803079)) (node (lf 6510092321) (lf 7600977376260437671960) (lf 6510092321) (lf 6510092321)) (node (lf 99739700883462732043010058) (lf 963882476215369804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369543845) (lf 1062960575552520266) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 3228003) (lf 107763548586026) (lf 918820095354028164)) (node (lf 1941669) (lf 900805695434719260) (lf 1941669) (lf 1941669)) (node (lf 102158438020455122562727954) (lf 1004410478170505224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186217) (lf 7305739390291907379208) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429659287) (lf 109955995164736) (lf 120958627840056) (lf 14429659287)) (node (lf 8120639543) (lf 113255335444526) (lf 8120639543) (lf 8120639543)) (node (lf 103971162662587912732344344) (lf 860288694903832612) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846250203) (lf 7453313345080875483148) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569883) (lf 112155823800336) (lf 120959835799626) (lf 51131384569883)) (node (lf 1663171) (lf 102262635135034) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 7748461254658811691028) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 8560181053094384680996) (lf 40133852274697)) (node (lf 1876133) (lf 8043744270026546003992) (lf 1876133) (lf 1876133)) (node (lf 8634058123378647646346) (lf 1135019264605814860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642343) (lf 1004421478253002834) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1224996691971784716) (lf 3457393) (lf 103366038880306) (lf 1224996691971784716)) (node (lf 3691405331) (lf 1008892084881096732) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 1004384090159480844) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 7969885227341442498568) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846089) (lf 702645106632753168) (lf 8560172059089269456956) (lf 48932092846089)) (node (lf 67623924883483) (lf 123153356161070) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357961242) (lf 972882533879054372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484285) (lf 7969876222341210996748) (lf 16980484285) (lf 16980484285))) (node (node (lf 88521223348365) (lf 7600761203478323494936) (lf 8707908158857985982556) (lf 88521223348365)) (node (lf 1630279) (lf 981896874993221696) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095537184) (lf 1004423675531460664) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3424537) (lf 7969885233938512265236) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 115458653700116) (lf 155653)) (node (lf 121506572181645) (lf 9297861658262689251352) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 113257751363648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441441) (lf 891817742196850748) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10268778631) (lf 3195211) (lf 115459727441956) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 981868289167409176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 8265123242996786741326) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860028488) (lf 1062972122102333528) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1812111379) (lf 3375481) (lf 7305793456577180106802) (lf 1812111379)) (node (lf 133603213631667) (lf 8265105201110486532124) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731908) (lf 1004400582834143244) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16913416420) (lf 120955406614536) (lf 16913416420) (lf 16913416420))) (node (node (lf 84122774184073) (lf 83568521052176) (lf 8117477222917199183932) (lf 84122774184073)) (node (lf 138001394393267) (lf 837769590544482358) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 1062954526426628132) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 8560181039900245147660) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 3211559) (lf 7305658340891777351716) (lf 1335443)) (node (lf 778263) (lf 7600878297068635340824) (lf 778263) (lf 778263)) (node (lf 40136939708425) (lf 138546787516480) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 909834883244310596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3490133) (lf 97867675353126) (lf 9597722763)) (node (lf 12416491657) (lf 7527091322972686172188) (lf 12416491657) (lf 12416491657)) (node (lf 130305886822541) (lf 1008923972329013334) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 81372987424776) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 83567178965016) (lf 7231970454783723536440) (lf 1220629)) (node (lf 3825508373) (lf 918836583665713198) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002144061571270) (lf 1044957718492545036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 8707529812508821061644) (lf 16577781943) (lf 16577781943))) (node (node (lf 6789122479188201341064) (lf 102258474074128) (lf 8707755023276515573828) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 7896125297933001785398) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398229021) (lf 1062972118746890278) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 6125057704176870785044) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 8560090981101837107236) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 981868287690801176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595131529) (lf 963880278936961096) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258149) (lf 14966898758) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797105876965343236) (lf 3342685) (lf 118758396592166) (lf 9887797105876965343236)) (node (lf 1548459) (lf 1008892084880932892) (lf 1548459) (lf 1548459)) (node (lf 999912930287337614) (lf 1004392885984198664) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906676941) (lf 7305676339897124077576) (lf 15906676941) (lf 15906676941))) (node (node (lf 85772108734596) (lf 85769960579100) (lf 8707746009480191049784) (lf 85772108734596)) (node (lf 135802102669491) (lf 918844280247222318) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 14966489108) (lf 53332287332425) (lf 53332287332425)) (node (lf 8255332443) (lf 6789167508031340363788) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698127515) (lf 112155286831120) (lf 8707836088069808390212) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 1008908577555349562) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139103322218715) (lf 1004410480989077554) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249042656) (lf 8707610881700160389140) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 7305793448880598712356) (lf 13355786375)) (node (lf 303139) (lf 918817894384107544) (lf 303139) (lf 303139)) (node (lf 129206509478091) (lf 1135019264605585484) (lf 129206509478091) (lf 129206509478091)) (node (lf 7047274535) (lf 14496292952) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301739535) (lf 3228009) (lf 118758665027626) (lf 5301739535)) (node (lf 15906349221) (lf 8043699236229295472668) (lf 15906349221) (lf 15906349221)) (node (lf 133605361344659) (lf 9127583752) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200706664) (lf 103363220307976) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14429905047) (lf 138546787123235) (lf 8707809059874974351416) (lf 14429905047)) (node (lf 8120705081) (lf 119852807913518) (lf 8120705081) (lf 8120705081)) (node (lf 123709622395033) (lf 1004410480049553444) (lf 123709622395033) (lf 123709622395033)) (node (lf 14020102025499227553884) (lf 8560117989505461846028) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51131384569869) (lf 123151745450000) (lf 8707854105766852788298) (lf 51131384569869)) (node (lf 97926090784102505085681668) (lf 918844280247222336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794719) (lf 1004410481391730744) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 7969840197942238478356) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 129752305074196) (lf 155655)) (node (lf 8117288054694580748428) (lf 918817891967942680) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113812943986823) (lf 7516880960) (lf 113812943986823) (lf 113812943986823)) (node (lf 1153045214564941984) (lf 12617244732) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 110511187370117) (lf 3342667) (lf 129753378816036) (lf 110511187370117)) (node (lf 1368229) (lf 83570937692184) (lf 1368229) (lf 1368229)) (node (lf 59929625468997) (lf 117655261069396) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925227) (lf 6789032397843495747592) (lf 1925227) (lf 1925227))) (node (node (lf 5570256915) (lf 3539321) (lf 8707746006181656166450) (lf 5570256915)) (node (lf 1089973376620322978) (lf 1008892085954936860) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587207) (lf 1004406080392364044) (lf 48934106587207) (lf 48934106587207)) (node (lf 2064612) (lf 8560262102494514708488) (lf 2064612) (lf 2064612))) (node (node (lf 119307280507017) (lf 83570936971280) (lf 120958896275516) (lf 119307280507017)) (node (lf 9224227824150620029082) (lf 927841584031465526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1004403883113906214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 8707773006888699510796) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 6789167521225479897124) (lf 1409359877)) (node (lf 1319055) (lf 819738702581776408) (lf 1319055) (lf 1319055)) (node (lf 57730333745221) (lf 8043699260418551283784) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 14966882372) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3490135) (lf 101166210285606) (lf 11476787339)) (node (lf 1908921) (lf 7379535384781250838556) (lf 1908921) (lf 1908921)) (node (lf 1062962225558880396) (lf 123153356292192) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930667) (lf 8559955857719852957704) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946361877) (lf 83570937061400) (lf 7748479288848530505784) (lf 1946361877)) (node (lf 1387141674337452052) (lf 1008908577555300398) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9076798001593970114710) (lf 1004392886789505044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 7231862344203410636812) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7969822190145161576584) (lf 123151745138704) (lf 8707773037675025088580) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 9298077847537477845046) (lf 16980091067) (lf 16980091067)) (node (lf 53332555767837) (lf 1004406082405629994) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 7231862348601457147924) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 7748461263454904713252) (lf 13221666949)) (node (lf 4362346525) (lf 1134990677303099416) (lf 4362346525) (lf 4362346525)) (node (lf 1044945627757707400) (lf 1008916275210747976) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906709733) (lf 1062972120894373958) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537246859) (lf 3440993) (lf 7231925411090868355114) (lf 10537246859)) (node (lf 11476967565) (lf 7527172387765978988572) (lf 11476967565) (lf 11476967565)) (node (lf 1728595) (lf 1004400582565707784) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 7305712368694143107080) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838675991) (lf 5637693486) (lf 7748542339243313807416) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 109958679560238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 1062954525352886292) (lf 48933972287513) (lf 48933972287513)) (node (lf 8255135803) (lf 7453286323483111211020) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 138546787123216) (lf 118760544075846) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 7527172404258653405242) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103053766813) (lf 12819251250) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 97866467393556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 7969876235535350530084) (lf 13355901063)) (node (lf 1351843) (lf 8265069170114444247064) (lf 1351843) (lf 1351843)) (node (lf 129206375243915) (lf 8265123241897275113548) (lf 129206375243915) (lf 129206375243915)) (node (lf 15638257863) (lf 14967079004) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706439) (lf 3244397) (lf 7231952437086679138354) (lf 13892706439)) (node (lf 11142112669538808283150) (lf 9298077833243826683932) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 1004421473286946824) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332403) (lf 107761266884616) (lf 8255332403) (lf 8255332403))) (node (node (lf 48929945346057) (lf 112155823800387) (lf 8707908139066776682552) (lf 48929945346057)) (node (lf 12416639129) (lf 138546787287086) (lf 12416639129) (lf 12416639129)) (node (lf 119311374549144) (lf 1004413778584485924) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980599021) (lf 103363488743436) (lf 16980599021) (lf 16980599021))) (node (node (lf 85837127663781805736280076) (lf 1135030259721961488) (lf 127557845188696) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 1008916274136809536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 12819300408) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 107762072190996) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 8117540251321749930004) (lf 1138821)) (node (lf 8117414157133615890572) (lf 981868287690653720) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489772093634) (lf 117655797940288) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942181) (lf 972882535489667132) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3490127) (lf 8560262117887677497380) (lf 1138699)) (node (lf 1368201) (lf 85766202310684) (lf 1368201) (lf 1368201)) (node (lf 121509793849541) (lf 119854821228628) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742763) (lf 76974940848136) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3391869) (lf 118759201898546) (lf 12013707411)) (node (lf 4094107699) (lf 1134992876326813724) (lf 4094107699) (lf 4094107699)) (node (lf 103367511432038939215052822) (lf 909832137485139980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307817394325) (lf 85766202163216) (lf 8117513251714218213436) (lf 119307817394325)) (node (lf 4362575931) (lf 100063611715638) (lf 4362575931) (lf 4362575931)) (node (lf 53332555817045) (lf 1004411579695415334) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 127552744914956) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3440943) (lf 93469494558756) (lf 2483134469)) (node (lf 1269903) (lf 837753099212242968) (lf 1269903) (lf 1269903)) (node (lf 119310502125765) (lf 927851481917931592) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 1004423676336767044) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3277145) (lf 8707709970787567370278) (lf 13624500363)) (node (lf 32438747488267) (lf 837755300114546716) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 1826879) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 90169080578056) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 83418980732527781374738436) (lf 918820090991108124) (lf 8707709980683172020280) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 109955995140142) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1004403881905946644) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259286072) (lf 7969732107153134878732) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3959660571) (lf 900819985864507408) (lf 127556503011396) (lf 3959660571)) (node (lf 1564735) (lf 100063075008566) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 11409285162) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 7969732111551181389844) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 8707691955289546227748) (lf 1006706695)) (node (lf 6509830169) (lf 8265042148516679974936) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 927853679062138956) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1004418179181199434) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3539297) (lf 8560118005998136262698) (lf 112710479093893)) (node (lf 15906201741) (lf 8043681221830785957916) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020456222141603906) (lf 1004406080123928584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 8707664918298619166728) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 8053612590) (lf 8707773031077955321912) (lf 10268893331)) (node (lf 1515577) (lf 1008918473160097838) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 1004396186398179364) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 8707664920497642422284) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 109958679560208) (lf 8707908146763358076998) (lf 15944730714125)) (node (lf 680003) (lf 918836586618650682) (lf 680003) (lf 680003)) (node (lf 139103053652125) (lf 1004418177570586674) (lf 139103053652125) (lf 139103053652125)) (node (lf 3318163) (lf 6936804515414115024916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 3342661) (lf 108862657576996) (lf 13745036271623)) (node (lf 1351717) (lf 1008889885857841176) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456770) (lf 1008918474770874444) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577781927) (lf 15839256684) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035172900632860393480) (lf 3375473) (lf 8560118010396182773810) (lf 10035172900632860393480)) (node (lf 91277957943849737030778894) (lf 8265069172313467502620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369429) (lf 1044909887320743944) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990867) (lf 8560172030501967134728) (lf 1990867) (lf 1990867))) (node (node (lf 48932092846101) (lf 7516880963) (lf 7748515319844572790844) (lf 48932092846101)) (node (lf 32439015923739) (lf 1008926169741606958) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 945860936114782244) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 7305793435686459179020) (lf 17249050845) (lf 17249050845))) (node (node (lf 103914386186389) (lf 702645109048705048) (lf 129757942218856) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 927853678659469376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 972882535221231672) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 8560172037099036901396) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 8707854076080038838292) (lf 1204359)) (node (lf 221207) (lf 1134990677302951960) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 123152819290176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843843) (lf 1044940129527726140) (lf 843843) (lf 843843))) (node (node (lf 5033271307) (lf 3227987) (lf 6789167522324991524902) (lf 5033271307)) (node (lf 15637733513) (lf 85769423536156) (lf 15637733513) (lf 15637733513)) (node (lf 121509793849485) (lf 1135030259721961556) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726059) (lf 6051198663690790535176) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3383707) (lf 8117540267814424346674) (lf 12013756563)) (node (lf 4094058517) (lf 1008906378532012078) (lf 4094058517) (lf 4094058517)) (node (lf 119311441649815) (lf 14966423564) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 81373255860236) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349897) (lf 1008892084880637968) (lf 108864805060676) (lf 101715631349897)) (node (lf 8389107771) (lf 900819988549009462) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294605) (lf 14966636582) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056415) (lf 8707836057283482812428) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 6936777502612443775012) (lf 4630814725)) (node (lf 1564823) (lf 918817891968090136) (lf 1564823) (lf 1564823)) (node (lf 119310502125705) (lf 109958679658568) (lf 119310502125705) (lf 119310502125705)) (node (lf 8929278100447367282850) (lf 909835989198389318) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42332338626571) (lf 3490139) (lf 8707745999584586399782) (lf 42332338626571)) (node (lf 15772115115) (lf 918820090991345692) (lf 15772115115) (lf 15772115115)) (node (lf 113813078204559) (lf 1004379691844468744) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639757) (lf 6272640657369000624136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 702645114753925252) (lf 85767544659996) (lf 7748515317645549535288) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 123151745286190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 909832138022010900) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 6936723446222775697420) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 1008908577555300368) (lf 8560235113882099269700) (lf 85232590957988797898440714)) (node (lf 516143) (lf 100063612108854) (lf 516143) (lf 516143)) (node (lf 105181121531399715726983244) (lf 860290894866645042) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8657969249) (lf 6567788569145960087572) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 7969840206738331500580) (lf 4765048839)) (node (lf 10805813401) (lf 918817892505059352) (lf 10805813401) (lf 10805813401)) (node (lf 99740291179273090748661770) (lf 981896874993287244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 1062972121162809418) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3309923) (lf 8560172049193664806954) (lf 1171471)) (node (lf 1548429) (lf 9298059818845317169180) (lf 1548429) (lf 1548429)) (node (lf 102158438020456222074355730) (lf 891817738707189768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 101164197019656) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159251) (lf 112155286831139) (lf 127555697705016) (lf 12282159251)) (node (lf 35737953558553) (lf 1008919572671741998) (lf 35737953558553) (lf 35737953558553)) (node (lf 103972048137830297449857048) (lf 1004403882979688484) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16846250171) (lf 101164465455116) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477261) (lf 981896874993221648) (lf 127556905664586) (lf 33537319477261)) (node (lf 1728707) (lf 1135009369000935482) (lf 1728707) (lf 1728707)) (node (lf 9298167940976811278492) (lf 1044940128856637490) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 8707755005684329529380) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 981897974504915022) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642341) (lf 990907379560972370) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1224996691971784712) (lf 3482023) (lf 7748479285549995622450) (lf 1224996691971784712)) (node (lf 7717969971) (lf 85769423847452) (lf 7717969971) (lf 7717969971)) (node (lf 51133264076869) (lf 860277698176778252) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 8560181037701221892104) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210772) (lf 819738698689216528) (lf 8707746011679214305340) (lf 84628054252200188107210772)) (node (lf 94902964506261946789871642) (lf 1135030259721961518) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357895706) (lf 1004421475165995044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980353213) (lf 8117450174931155845132) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914654638229) (lf 702645110390882328) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834058006599) (lf 1008918473160097856) (lf 47834058006599) (lf 47834058006599)) (node (lf 12987084341976450695200) (lf 1044940129259290680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 8560181044298291658772) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 118757188632596) (lf 286725)) (node (lf 121508719730837) (lf 819738698689396760) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768159698950) (lf 117653516222528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942040) (lf 1004411581171810364) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370119) (lf 3244363) (lf 118758262374436) (lf 110511187370119)) (node (lf 12282290311) (lf 1008889886931681304) (lf 12282290311) (lf 12282290311)) (node (lf 59929625469003) (lf 1008919574282502222) (lf 59929625469003) (lf 59929625469003)) (node (lf 15638257865) (lf 5460866824533992112136) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 3424633) (lf 107764085456946) (lf 3422724115)) (node (lf 133602945163411) (lf 963856090218020892) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544200349672429731860) (lf 860288693293219852) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2064626) (lf 127552476479496) (lf 2064626) (lf 2064626))) (node (node (lf 101715094462613) (lf 963853888912556048) (lf 8707773033276978577468) (lf 101715094462613)) (node (lf 102816351084699) (lf 7527109351664846848054) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 1062972118612672548) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007735) (lf 111060070252556) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 91270471270436) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 819738700702728216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57730333745223) (lf 138546787582016) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 1004413780731969604) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3359063) (lf 7969795171841569341478) (lf 10403029131)) (node (lf 15637880997) (lf 819740899725983772) (lf 15637880997) (lf 15637880997)) (node (lf 130306960629901) (lf 1008926170815397978) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 7748299118475156291592) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946329107) (lf 83567380529176) (lf 7305757431078695960632) (lf 1946329107)) (node (lf 4093943829) (lf 927843783054671918) (lf 4093943829) (lf 4093943829)) (node (lf 8191327264458147414166) (lf 1062954524816015372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 6125057699778824273932) (lf 16577650871) (lf 16577650871))) (node (node (lf 7969714099905612644488) (lf 4295344144) (lf 111063828348996) (lf 7969714099905612644488)) (node (lf 8389107741) (lf 8265060179407863906358) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605853) (lf 860285396771553322) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 6567779561946705330196) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 6936804524210208047140) (lf 10000375941)) (node (lf 1318945) (lf 1008889885857677336) (lf 1318945) (lf 1318945)) (node (lf 128107668906121) (lf 963880279473832008) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 1004418178912763974) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797112474236461066) (lf 3318163) (lf 127554489745446) (lf 9887797112474236461066)) (node (lf 1400973) (lf 85769423683612) (lf 1400973) (lf 1400973)) (node (lf 1071978770998050958) (lf 1004393985495842824) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484301) (lf 93467615510536) (lf 16980484301) (lf 16980484301))) (node (node (lf 1677910035) (lf 4295344163) (lf 108863999754296) (lf 1677910035)) (node (lf 135801968418983) (lf 109956800512046) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769429) (lf 1004418175557320724) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255332411) (lf 93467883945996) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627475) (lf 5637668880) (lf 8560280149878373056580) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 102262098100282) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890977949) (lf 891817741525762098) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 7231925398996240449556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 7453367401470543560740) (lf 11208351879)) (node (lf 319523) (lf 918817894920978456) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 8043744298613848326220) (lf 113813212455051) (lf 113813212455051)) (node (lf 6912794663) (lf 14967046232) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723147) (lf 3309929) (lf 127554758180906) (lf 5301723147)) (node (lf 15906349197) (lf 8265060165114212745244) (lf 15906349197) (lf 15906349197)) (node (lf 1089990970954113218) (lf 14966390792) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 7969840191345168711688) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 138546787147840) (lf 8117540271112959230008) (lf 1253401)) (node (lf 8120639513) (lf 123151745450030) (lf 8120639513) (lf 8120639513)) (node (lf 123159866687688) (lf 891817740586237988) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020102025499227553852) (lf 8707691942095406694412) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85835946946058649289785356) (lf 7516880912) (lf 118761349382226) (lf 85835946946058649289785356)) (node (lf 97926681079912863791333380) (lf 109956800512064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 8560136008302017871892) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 7969939277134040809492) (lf 155659)) (node (lf 8117414157133615939732) (lf 927825091356901400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023060679) (lf 8053751872) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564909216) (lf 14966816828) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 13490004101) (lf 3359055) (lf 8117513238520078680100) (lf 13490004101)) (node (lf 12416508069) (lf 1134990677303492632) (lf 12416508069) (lf 12416508069)) (node (lf 51132458639373) (lf 117655797940308) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 6936606350433440595976) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570453523) (lf 3187075) (lf 108863597101106) (lf 5570453523)) (node (lf 1089971177395601554) (lf 1008892086491807772) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426781003847) (lf 882810539720867852) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 8707854069482969071624) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007063) (lf 1134990677302771728) (lf 127555966140476) (lf 119309428007063)) (node (lf 9224227824150619963546) (lf 100061195796534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1004406082137194534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 115458116829196) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 6936741473815424745508) (lf 2483101701)) (node (lf 1564833) (lf 819738703118647320) (lf 1564833) (lf 1564833)) (node (lf 48933166948361) (lf 8265060189303468556360) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3539287) (lf 7231970444888118886438) (lf 13624270987)) (node (lf 1908873) (lf 7527109337371195686940) (lf 1908873) (lf 1908873)) (node (lf 1062970472097464460) (lf 122606552866852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722712141) (lf 8707529810309797806088) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46731190542357) (lf 83570937323544) (lf 7969840217733447778360) (lf 46731190542357)) (node (lf 1387139474911428628) (lf 102262098051118) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1777753) (lf 1004393986301149204) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 7305649320498383061004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7969822190145161560200) (lf 8053440528) (lf 115461874925636) (lf 7969822190145161560200)) (node (lf 139100906021021) (lf 927841586850152502) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057741) (lf 882798991828877354) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 7305649324896429572116) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 7969822192339821985828) (lf 13221798021)) (node (lf 6509830173) (lf 7527172385566955733016) (lf 6509830173) (lf 6509830173)) (node (lf 8560262138234951729288) (lf 1008916275747618888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908965) (lf 13557555274) (lf 1908965) (lf 1908965))) (node (node (lf 112710479093899) (lf 3473761) (lf 7231952432688632627242) (lf 112710479093899)) (node (lf 15906201765) (lf 7600959364060951412764) (lf 15906201765) (lf 15906201765)) (node (lf 50033618231379) (lf 860288693024784392) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 97865662087176) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691175955) (lf 123151745138723) (lf 7969903268128231079992) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 109959216431150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 1062972117538930708) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599027) (lf 97865930522636) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 918844280247222288) (lf 127556637229126) (lf 14698373275)) (node (lf 565315) (lf 900822187572265018) (lf 565315) (lf 565315)) (node (lf 139103322218701) (lf 11946156082) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227907) (lf 7969795161945964691476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 8117450188125295378468) (lf 13356032135)) (node (lf 1368227) (lf 927825094175735832) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 981896877006602316) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 15570821224) (lf 16040911047) (lf 16040911047))) (node (node (lf 113259295359110) (lf 3309933) (lf 7305739413381651562546) (lf 113259295359110)) (node (lf 11142328850567594852390) (lf 927827290783072284) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 990896930509520904) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 7748515291257270468616) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143619751945) (lf 119857706909780) (lf 7305793462074738245692) (lf 18143619751945)) (node (lf 12416630936) (lf 1008923970718318638) (lf 12416630936) (lf 12416630936)) (node (lf 1008925627905540248) (lf 12819136548) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980599005) (lf 7748479264659274694668) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663780156267462668) (lf 702645107840745496) (lf 129756868477016) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 109958679560256) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827035) (lf 12348809272) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 7748515297854340235284) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 8560262109091584475156) (lf 1204357)) (node (lf 270363) (lf 1008889885857529880) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 1008926169741606976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 827459) (lf 1004421476776607804) (lf 827459) (lf 827459))) (node (node (lf 1006739467) (lf 3539279) (lf 8707836070477622345764) (lf 1006739467)) (node (lf 1908903) (lf 900805692213280796) (lf 1908903) (lf 1908903)) (node (lf 130305886871749) (lf 1135026961187029076) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255266859) (lf 8117197971152999383048) (lf 8255266859) (lf 8255266859))) (node (node (lf 14161191059) (lf 3416479) (lf 120958225186866) (lf 14161191059)) (node (lf 3825623077) (lf 100059853537326) (lf 3825623077) (lf 3825623077)) (node (lf 119311441748167) (lf 1004413776973873164) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 6936642381429482881036) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 900805692213133328) (lf 8117540273311982485564) (lf 101715094446217)) (node (lf 35738222026781) (lf 1135007169977516086) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817037) (lf 1004413778718703654) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 129751768203276) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 7969759141945038684196) (lf 4630618117)) (node (lf 1564827) (lf 837753101628162072) (lf 1564827) (lf 1564827)) (node (lf 128106595147973) (lf 963880277192114248) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 1044942878508122180) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453367402570055188518) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 837755300651417628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339945998) (lf 1564767) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408012) (lf 7969732104954111623176) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 86321931657363) (lf 918820090991370268) (lf 7305793459875714990136) (lf 86321931657363)) (node (lf 30239992635415) (lf 112155286831150) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 860290892853379092) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543862660726840) (lf 8117306059743079727116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6107144219) (lf 100063611633680) (lf 129755526299716) (lf 6107144219)) (node (lf 532543) (lf 100063611879478) (lf 532543) (lf 532543)) (node (lf 51132995575837) (lf 14966669354) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034801) (lf 8117306064141126238228) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 7231970443788607258660) (lf 1543577607)) (node (lf 4362346513) (lf 900803495874592792) (lf 4362346513) (lf 4362346513)) (node (lf 58829174300683) (lf 8043708269816829296716) (lf 58829174300683) (lf 58829174300683)) (node (lf 1876165) (lf 1004421477716131914) (lf 1876165) (lf 1876165))) (node (node (lf 13758472325) (lf 3162467) (lf 103365502009386) (lf 13758472325)) (node (lf 1548453) (lf 8265042150715703230492) (lf 1548453) (lf 1548453)) (node (lf 102157552558725185994768402) (lf 882810539452432392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 131407344877774) (lf 6936804508817045258248) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893319) (lf 138546786975779) (lf 115461069619256) (lf 10268893319)) (node (lf 4362543159) (lf 112157702848558) (lf 4362543159) (lf 4362543159)) (node (lf 66526426767385) (lf 860285396368900132) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537051025421) (lf 109959216431120) (lf 115462277578826) (lf 33537051025421)) (node (lf 1614019) (lf 963872580610719802) (lf 1614019) (lf 1614019)) (node (lf 1135030266232520908) (lf 1004421476105519154) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 7969885242734605287460) (lf 13745036271621)) (node (lf 1315106069256880132) (lf 83570400591896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8043708269824413548682) (lf 9298167931624653324364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15503777959) (lf 15838576735) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035172900632860393480) (lf 3408241) (lf 7231970451485188653106) (lf 10035172900632860393480)) (node (lf 1466419) (lf 963856087936303132) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1062954524547579912) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990835) (lf 8707745983091911983112) (lf 1990835) (lf 1990835))) (node (node (lf 31338296188937) (lf 1008923975214694486) (lf 7969876248729490063420) (lf 31338296188937)) (node (lf 67623924949035) (lf 119854821228590) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694811) (lf 945846088077295652) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249050813) (lf 7453367388276404027404) (lf 17249050813) (lf 17249050813))) (node (node (lf 121506572230805) (lf 7379400274593406222360) (lf 8560280157574954451026) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 112155823800384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12987084341976450695256) (lf 1004421476508172344) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326229) (lf 8707745989688981749780) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 8707908119275567382548) (lf 1335431)) (node (lf 221199) (lf 819738699360550936) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 123153356161088) (lf 1646665) (lf 1646665)) (node (lf 843811) (lf 1062954528037240892) (lf 843811) (lf 843811))) (node (node (lf 2885902347) (lf 3277139) (lf 93469628776486) (lf 2885902347)) (node (lf 1515685) (lf 85769960407068) (lf 1515685) (lf 1515685)) (node (lf 130305886871693) (lf 8053981268) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 6567707497755597504520) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161240211) (lf 3473791) (lf 8560262125584258891826) (lf 14161240211)) (node (lf 3422855189) (lf 100063611633710) (lf 3422855189) (lf 3422855189)) (node (lf 135804116164807) (lf 1004418175020449804) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 7969660049559096819724) (lf 16577880279) (lf 16577880279))) (node (node (lf 119307817394313) (lf 85769423388688) (lf 7969885260326791331908) (lf 119307817394313)) (node (lf 68723570860061) (lf 900819989085880374) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 1004418176765280294) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 8560280119092047478796) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 7231925407792333471780) (lf 9463472261)) (node (lf 1826967) (lf 927825091357048856) (lf 1826967) (lf 1826967)) (node (lf 128106595147913) (lf 109959216529480) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 1004413780866187334) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559941) (lf 3178845) (lf 108862791794726) (lf 15944059559941)) (node (lf 15771984011) (lf 85767544635420) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717199) (lf 860268901815189512) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484331) (lf 8707610875103090622472) (lf 16980484331) (lf 16980484331))) (node (node (lf 85772108734610) (lf 981874339434151964) (lf 7969876246530466807864) (lf 85772108734610)) (node (lf 93696104730989123407757334) (lf 7516717102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 1004413777510744084) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615731) (lf 91268860657676) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361555) (lf 102262634922000) (lf 8707809066472044118084) (lf 10537361555)) (node (lf 1564859) (lf 900822184887844922) (lf 1564859) (lf 1564859)) (node (lf 105180088500219139439820828) (lf 1004406082942500914) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8657969217) (lf 7231871355800711905300) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8117414159328276348964) (lf 9597689991)) (node (lf 15100813469) (lf 7896125281440327368728) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233316286277107722) (lf 1008918473160163404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449944167) (lf 14093639762) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973579) (lf 3342691) (lf 8560181056392919564330) (lf 1140973579)) (node (lf 1941693) (lf 7600977378459460927516) (lf 1941693) (lf 1941693)) (node (lf 133605361377491) (lf 1004411577682149384) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657386792662171752) (lf 8560117987306438590472) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429642899) (lf 112155286855744) (lf 129754720993336) (lf 14429642899)) (node (lf 66524816023607) (lf 113257751363630) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 860290893927120932) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846119099) (lf 7748461250260765179916) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 1008918473160097808) (lf 129755928952906) (lf 33537050976269)) (node (lf 1613893) (lf 981886981401952314) (lf 1613893) (lf 1613893)) (node (lf 1135028616763637916) (lf 1062954527366152242) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3293449) (lf 8707691946493453205524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 111061680865316) (lf 9740205138888510980100)) (node (lf 30239724199943) (lf 963853890657894424) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 1008919572671791182) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 990907373118521426) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1224996691971768328) (lf 3506545) (lf 7969840214434912895026) (lf 1224996691971768328)) (node (lf 7718002739) (lf 85769960718364) (lf 7718002739) (lf 7718002739)) (node (lf 51133264076821) (lf 1004392886252634124) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 8707754990291166740488) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 837753097467133968) (lf 108864268189756) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 8053981230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 990896932388569124) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 8560172032700990390284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 8264843990133075312664) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768226848834) (lf 112157702848576) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12987084341976450662432) (lf 1062954527768805432) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3522841) (lf 8707754996888236507156) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p34697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c427346718cea19c43d552fb89ea13ec77852f984ba06925edcaff17b60e5c60752f787ba045c275519589f6465297ac7550719423e8478fb309ee3eda847c50309f6423a5eacc0115d60e5c5ea52f387ba13aa978c66300b61a0c977c08125db239c3efc8c70fbd49b63718833a4da20ca975c0e305e50e3e1df838ea5d30efc3aa838ea5cf070c10851d38f5e1da28cfc6430d050f961e783e49f4309a404d82b89f173e2c8e1842b233d3e2e218842523a53e062ab8c429efb150c29e8541189d3dde7bb8f811efa120c7d04f819eee3e2c2408f80a5cb10c432183e89f17121c7bbcf8d1f1612347bb52e3a4c21f8a970c7b10ed14b7e0ad8528a5bb0efc37986f707214726244848523914b6e01b92d2a5b308a411981a6a5af0efc37986f707154b5613480a305714b4e32383ea90e7231c43952d1845208cc0d647f5918e1fd2967c6530ef61c12966c77d0e0d4b2e43a87f790b61fda964c48d091e3a6a417c13303d51fb62a385fa8e3709643de85e50d9e0ef407183711192233c48e88fd101a20cc48d87ed11f64b1c17980fb01fa1b8437182b30cca016404d802b0d2a190415c8831105e231c48187d311b6209c0088625050a053c38d82270f1a06c439e838ea58f1b3c962c3bd01c60bc2961c915122e23da960c7b507914afe2f287bd0bf9482e06c80cd2416019c01352bda4c2205a95dc3d90be617c420e41af81460ada0d5c1ab045606ba277c12109dd0cf61dd833ca5731f6c4365281876e4a0295bc03107cd4ad68d8848d23d50c1e0139223060e0d3a959d1b109223e42958c0ab08ed4abe0e281c108ed4ab62708c7ca5572174954c91d10654a9e2f285fd03d24a964658805922e2012951c15b03594a863de85e50d9a12e494fc6e324da223a94ec7510e9e18f294dc69f0dad4a660558478a51f4a5c8db928f234d4a5e94b848509063e5a94bd1df09223e1a94aceed25273c242418f00a5231d4c2e6877e8afb06dc2be528f8916120c7bc528d815611ea945ceed1e12124474a5289a51246dc2478f96a51312342498f78a50f3e4c8f9849123654a162f2825b250217f4941c86511a3234c468528184b60f3293fc5ef077e1d7c3d5527d8e02048418742158de21c22109c2130452085292cc62524b21ae293dc66700ba101293cc27700fe49de40c87db92221f6a93ac11524e7011c1018142a4e3074c2b987610bbd49a6476881a914f229c48e87f8a4cb011c10280daa4bb1f24435525991d6243c46b46b58d261ad292bc6950d69495612e81a8a4a30f9c926c6b910de23b648188ec8fab21cc3ea9247903e09da920c72702ca0d3a441c883121e21aa91ec883121e205a918c191030a091290ec4a307f1222e37f875f0621208e39381650a511aee3fe88d3121505163a9858c827f051400b813e8c1f17b430746b787b6208a309c6bb0c261ada43bc693090e1ae2411c6a7016a11e23e6c3d708820fda004c11302220912003c00700121f3401782d924c60f5c01483f9005e195484647cda43a002203cd2651045002691e802b05b63e5a003c0e300f2039406e802f005a1f3416c8fb105b2001c926802f0012000c43b847f093241fc349845d11161f54418925d206921de1eb8029246235cc6b790352416497443b9026a46300a406d802124090fce1eb83f2800f487416c8006a41707cc0fd80cd048a04449054007805e422c92b865107ae00a40039240a43b0b64926520b84de036c01381f303f6482a43fc273243920b6004800324a9131e2f984c6800f002400380010cce0a0c2018829104b231c43f47cda47a038c918802b24b200ac93488250f9a20b492e9250a46300ac918482ba48e20aa937c78d0dc6246c936c91d11e949ae4878882a46f0f5c1fc4877a46e49a23e4c7c910ed49a600380010cca0a0a933c87724cb243c4705263894a423291fc3d7247d4986487882aa4bf00840a1525d800e000c34a82b6913f056c12247d18fa2227a92dc663080549661468f3e91c71f344715257852e409a43cc7cd10f14956349845ca06b0b1c81a5253910e240c44e525185863d1a927c3d707ed4936018802f20d148e691c8830a4971ae4924c883248f243c47552458f621b8a921c9111049490683a843707ed48fe32b83f8a47b00bc0158f32a47704540a152398faa222a91bc825122220b291ac7b70e6948ce4878822a4630a8c7ca522f920620ba916c117028548ae07f9229919e489e47e87eca44b057c0b18026a44705840ae8026a443055c0aa8026972b1d4c0e2858c945f038c07e43cb876e0f2a386c115061d1c1e386862b0e0d0d66517835906ce0d6c50f4359945e2e541ac8a4a945f0d941ab8363145d487e2a485470a622a0289fd13f09e213f489e513fa27e13dc8b0521d822a1bdc187521b845608cc108521984ba05640d652178382071423d5215a42a45542489138a42b122c2429144a42712448b85211845a08d41084efb884610c42168efa84ef099413b520fa41e484418a83212081484687d831720b5483e878904b063644aa906c067241701ac12252098f2a1e3c0e7858ca40f0db40ac81aaa3ff01248ff5205808e050a808c4f309fa4042901d201240600ac0178f12a407480474e80351d0d4806016803300723a228fcd2011f3a123c8fc5201892212347cd51ff89320fe28fec25b0791) (ReplayFast.packedGroup 6 0x4e0e181834aa70308b411d81a6a6ff05641a8537d8caa0fc29bdc14d03014de63da83caa6ef097c2e9860ca6eb097c2e8860ca6e707142c753718d9a12da9b7c67708354db6231858ea6d749a435c536988c61e160e7875f0b1d1b963d0852a8dbf1b943c286dea6cf09349b2c7bf07954d8e07e93618fde21929afc7c107954d764688838a6b71f041e59359a50617f29abc0e5096d4d5616f935385ba12ca9a8c8f30dc54a960f692a50bf94d3e3a9858e9203219c480534d84c21594307534ba68e17fa3fec7fd10c94d262fe934791a223fa93cd27901f94c7e44787eaa6171b4417952f181fa49e437152eba44e201a972c7d110e14b6e11d81aca5a7237c46552c1a6824ade91480fca54f017c030824490231f4c408522ba4564d02943c22711b54a1607d86e124f31fc4480525b881214aa928c0e501f9482e0908701062147f6009801d02851c6e1df871aa393011c905430787820c1a491c3cf24a1248621592f0923f093c953491d805e49e248dc5e726151fb63dc87ec922f0edc9424915a5124a1a488c5e7263d243e24591c89213124496d43f980624b921edc3db07f1240e1de92ea91fb0edc96048fb879e4b4a469c3cf256d06be34c81ae8afb179c2be48c787a2496a1e6c3b707990bc61de82f0857309a415c42b784d20ada230c3d308c122f612b8a2e8bfb17942fe43ff87a20ffa202c3d108090cfe1dd833e850b099c142428384ce0a0a179c3bd05e50bb61de82ec88bb0f4c22e433b87760cea17ac3bd05e90bbe1de82ee90d30edc8fe43c9876e0f221e3c3b7078d0f161db83c487cf0f3c1f343e3879e0f8a1f5c3cf07d513661ea84d888030f44200440387a2100a203c3d1080d13561ea84d489bb0f5426e44d787aa135a2bcc5e70af112de2f584b6901b21a4406486790d2219a42bc86910ad212e434884a907721a441d47ff90d21ffa3f8c8690fe1089e4698226914b234c452480991a6202244ac8d31129216e46988bc8fdf234c3f747fd91a61ff2008c85b0021208642d88208fd3216c3f447e190b61f823e9c8c70fa51f9e46387e691e723f447d489391fa224a41bc8fd106d228e48488a2907f242441f48ab921222aa46fc917122922e648b88b89143245c4504851922e214246cc91d11b11f5e48e87d6916f247445b488f923a223a427c91d109d210e48e8842918723cc46148b591e622d242cc8f310b12136479884c837b240c0de48c192062302443c903110d1f9648187e4916724444594815921e20523e3c90f0f8d226648788988f1b247c3c648dd92461e3246dc9210f19236648d878c8c4b236c31248d791b2189240ac8d70c49204e46f86249023237431242279026089a407c811044d203640a82269003203c11347d7901a089a0dec801037900463eb80108fa71f4c00847cf8f9e00423e5c7cb00211f1e3e38010a68b12cc23d5343809a48da1bec3b906f90dfe1dc837e8af7179c2bd45138bd2144a28ac5e90a2912e62f584b888b70f4c22d445f87a6117a22cc3d308b1136e1ea84da8bf717942fd45f78bca17da2fcc5e50bf140462809010a65b096c996531d877e4c721fbc3d707ed05162f78144a43b0f5c90e530187ae4c0296fc5f125bd4c261389308a5eb0efc97a52ff87ba4bfa9a0c259257d4a063e09280a5ab1a6496a52af87b64aba958c3db256113be38084eea51b0f6c946488b84e6222a94cc3db253149ee1e8927a8f9b19443e64b958b9a2e52265c5f3099547fe1ed91fe87eb0f5c1fa45898bde16221f8c3d707e111f61ed847c88ef0f6c23b447587b611d2386c2730e1913162f984c4898717cc26144c98be613221a6c3c106990d461e0835086a70f041a944e787ba139a1c8c3bf07210e2e1df838a87130efc1c4428b84de0a2a185c27306150c3e139830e89d30f74274441b87b2106a296c5f10a5914ae2f8852a8a5317c4294434b87820d2a1a7c3c1069d0c4e1398312861b09cc186431184e60c42160c271058110761ec841c88330f6420c441587b2105220bc3d9082d11e61ed847888f70f6c23d44ed87ba13b2292c5f10a49149e2f885268c1717b430545918bde16422c6c5ef0b19162e2f7858a8b1f17bc2c7521787b6485a304c5ed0c11181e2f686068c1b17b4306532f87b24cba994c563265119d61ee8674904717c4411527d84e649f2920c3c124814cfe026923ea67b193c382533b840e04fa99cc17d266f23343fdc9090ff54cd610f81e6a66718cc38248ad91a622b2423c909108d4cc60e1820aa65f01bc33b841c87d30f3c1f4532d8bca1f042fd44eb87ba13aa995c5ad26194ca60ad930ea64f09341cb9325836a07aa991c7b90a8e16b49899321849e23540f5880b90d2202a986c25b26194c7e0dd874d099e15ea98ec7550715423e847906b1f5a13e483745ff8bca17fa1fbc04507ed4c6e2f885ed0acd4c662a785470a6a29f298bc3c102b20d2a98ac8cd120f242448353138bca093c2d685fa89d71c04275531183820334105530f8be21c8c207852a89d704842754f6f8b5a16dc63a4f179ede3c5c27d8f68a61b17943e085fb25060f2a985c1b7099e15e2984c3db0d4e18f2983c5ed0aca09843e1860aa43b012490e438d877e0e32982c229046606921fcc49507f14c0e118823f03494c0602783f8a5ff045c27652fd8be217b42b546758bde)) (q (ReplayFast.packedGroup 6 0x3002189c3131b31546e3e8887caa331f042cb8916a4ef49dc13b55178bd603a4113551590f21f2a4bec97d06be2602189d5130f5209041e09301246e0fc40098015002e00a4026804500920a2c31886330cba1a1c18984c908f10c4e1df83c106265454a8b83d3013a35046718e41083e35bc02d83bf07820c4c13295190f921f1c2028109020e142c9798dd2aa33205c13b831f0c8a3772a8bcd3d1ad60c7c6e5551599f2340c18f8cfcaa270f04a88c67700de0a2aa87c69b25190fde21c83f6aa1b024ca85c01b01b554269f981eaaa0f05ec0405505813a207c3f380c8aa07198c1ff55018afe4a32a7fc51729fb019420d54fb81461a6422f54f9813a0322a7bc657243953d61e094f3962e0d8450554f1894a48daa77c6f50e0553b632883f0a9d71a6c36443f5888a01141fa54e98ca2539e02492368f9b01343e6483798460d845c9480f8d9e0bbc41d88dc82d70ed40b58177106e0d845a0880f139520de1da83c1162e26cc407c0e3258e20dc40754e58dee0c32a71d3db0191538604d80c8a9bf0dcca6ec6951f41536e1e0819b06dd53663bd8706a9af1bd49fe54d5840a4812a69c7790e0d534637a94cf8ef21c2aa66c65509420fc2a65c42b0cc6016c20254c98cae0fdaa63c4230cc6467aa62c51725ed530e336841aa9831bbc08784d8a97f045c0a054bd8cae52ee22183f6a97303243b094b783a60ecaa5ac4450ca20fdaa59c6f525fd52c636786e0a907150ca4154af874623f2a56c3b90e862362a55c84310b952a63df938b84ae4e2aa53c86711b9529601e87d507c5528e271852c8df71bfc37d54a18e2a14fc398549f8d9e1b8aa4ec6792852113a9e9c0e927a5526e2488ff0a77b056c0d352d38b321d043d9824f277a0e9c9695499815e0294256543d84b20394a1e85fea92f10b48cf549580b200c404092b907c9524e0e7875f0b194cde12a807b266d524613093fb8f864fea9b0d3610799523e0da874306fd52361d692e8a917173c3e186c7075a1dfaa44c7b30b3217f2a43c7c129094fc612c93f0a90b09642ff5483829a1c5428941ed8b7607b2a40c821102551fe32583e883db0e7c0f6480791e6201aa3ec5a70b423272a3dc361029651e638b833ea8df150c2a78c8a9f033df45448a550a7e29f27becf7d1f023292a32d46514f2151452c546da8da51baa3bc5530aa2280aa3ac1e303ca3c7aa39c71528d6242c46888ad0bfe0864289546d8aa651b2a38c1650a5951bea378c470aaa294aa37c53b0a7a2962a36c5510a722a02a35c7150e6947960df820aa3573ddc48791ab09224792a34c11f023609128f1d1e31f3a12148e251f9a3f24702a33c5530a9230faa32c5510a8e2942a31c25307461ed41b183c8a8c30efc0e18244a8bf070c1c7545d838a11a42c7543182a650c2a2dc1fd001151660268140a82b50541f353e1875e4f829afc25b26bd4ec62e493b0a8af070c97a545586ae26daa29c6f727bd514637b87088ba7174c12f92e6a89f095c96387bf255221741e6544d836e168441753c384961ec406193c2a7c723649f1544ba45203ea904c78f24114f969f280faa887510c0e4830a85ab0b541c7544980b20a12a23c07b0301510e93e944306195116096824903d5215642a81eaa8871bfc2c6488b8f32222c1a754418082024aa1fc15d069550f625b88939126233aa1dc0d907564b9aa1cc115061550de0b2852aa86b056c29552d3a5a61da2a19c0e501c62d7a9f7c25127dd50c638e833c88d711ac0e6858ea85f024ca16c01d027550962319424a857054c38e9286a85301cc07e5427a63e03f2a12c78f0f26163c11a84c690ab202442a476b8d9e09f448141ed836a1d0c3b581eca847066c09f542182b6496aa0fc2350b1d4eee47188d6a413073c9dd9208a83b06e41bf541b8fd221d2a0cc2b900b2505e3e98830a82b1a0ca09c8e310d950463cf877ea81f01040a0540d88121322a05c75d057a0e3aa04c041254e009aa03c04507e54db63a9936ca80b10342625403838a171c10854018c5218dc38453eb85764faa9e0d3c1096d4ffe2af84e6a7fb193c38453fb8b9e18329fcc12f03d14fde12e8210a7eb0f2c0f693f3901221929f8c0e501f54fbe36680e525094f0e35993c2a7db14b4292815b0ae14fae1818026a7d306fc0e08026a7cf1bd497b53e5a44e203a9f1c8f50dc14f860e192e8a66f17fc99b8182a7bf195c38453dd8f221e643bf53db8fd223c29ecc2c105d14f5e3e187550efd4f5638f87aaa7a71b4425b46fb8df61eaa9e8c6d105e14f3e34193cd91c620629e5c86511a217fa9e4c03701914f1e0328092a78b1d4c2e2877ea787038c3679284a6f30e949bc53c1a63e03ea9dfc0e301f54ef62d987b30bf94e6e1d2939aa77749f41c653b98cae493a44fc5f1113d4ede46f885ea76b04e409b8026a767158495153778f864dda9d8c753038a4db29d7c25b26b54d2e9a586e0a75b115425b53ab80920fca9d4c21f27154e9e91485fe8fd74aa43f553a5847606929d1c2610c154e861e487fd03014e7e9118350a73b03a425c539b849a16cc9ad53998ebe16429cbc71d02a614529cac159069d4e4e22a93578d9a4d5a9c8c0e5097210ac371538f81c64e2a9c6c04701b54e2e1e5936101f54e263679367270f2404370476b8ed6202e4058918a70b07b4975d2eb01f5) (ReplayFast.packedGroup 6 0x1faac5d58b1a2556362f885f302ce066465e8cfd0102344c02c958ba65e3402ac4c5ef0be6561e34d8474ab0b17c42f9841f0862108c65e8d1327eb019420b53a98c8617c42f994c71a264cbc68086650d06107c218841700ca32f268bc481091e345a2ddc5bb0186092c3d883a527524fd2ac1cb012b03166457c557f8ebe073c1c7536f80de4dbaabed3150e6955ee1b68350aaf3504c3405577885a190ca89557580ba0a0a409c09d0912204a428c85106fd55ce3368418aae304240f0857529c2136c44c87e2aadf1f9c923556b899a164cab5556d8ea61622ab5c5890aea122462e55698aea3172ab3c64504ed559634d8478aac729742aa8c5e83431a9c23d418f8342063c12255618bae07142f0555f8cca0164141445d813a1a4c22e555d8cc610ac02d8402aab71994a2452bd8cc610ac3415243a4861f2a22ec48b08b93e8634a8277257a3e82aacc49107cd51c63939470aaaf006c23c5555882a10740328452a4970274349848b249611722e9c3af0ba5554e01a802f1d21554615d81cb0711386670c831b1bb1553e37a857f25fd55362ab8b0eaa971f042fe553baa7635bc65b82dd1a060c7c67c4d278906349aaa4d3790fae2172aa2c10f2a89551e325803d04ed551637784daaa7754ec70555438ca61c2aaa0c4830d261ae2a9fc095058154ee6b78cb72a7554f60b98080aa770c9c18d8d30aa7310c404054d18ca65342a9bc8671219540624e9500aa6b1eec39a9531921a219c1e6552f8f760f32a96c48d11f52e1e3148b86aa4b48cc141550f8faa0faaa86c6330c561a2aa7ac03f2a19537e1f49439a5ca1362727c6950d720e7c96a4e1d877e0f04a1c4a0786be0da45034dc780c6366613e82b09a8301640404d0f802e008406d4cb7877e0f04a72449f893e543a409c57508bd203e21883e68e5b3504a7043b58c660a2a031cd9900c6371c6e6416b885633f2031ce1d1a1e1914132806329be204c0b58499094654b41e8866304ee205c40d88ed076a393c734869310ee20543b086e70dd3195c38143b59026018c0b584a51ce90de6a9588f082d75494a6f8e1d1a1e19146cc83bf076a0f0414a829304ee205c40f88190f921f7c471952d07a2198c65b8ce31bda10ac02d80810dd21a0c340840502ce0da41b087150e5a53d40b58b8506f2203aa96d5311b31549673a881300c60b246d984a129be3874687864508fe0b7c13b881f0fce3464a708e6903ca382aa89c72f0d05204e71494df1c3a343c32282771c3a343c322806308fe3664a89881f10e6204c1f354df9b320a5470e802f19c5533e228924e9a1f54947374cd799ae00c40158d0e99af335c01b8cba9c83198c3404e37a9be20c641887e729c138766cc828d1add385637a92f29c23109472040639b320a5c0314e0597120d845f84e01a5720fa26c1c03107d24ae403f40639b320a340314313806221d443687e111c602041b0919e80c70c4c0318d639b0619143218d629b0738dc3258d8280c7366418980629ba718c43644dc18862467a6bac6531ae935fe0a6946b0d771aec0be4d7ba96220cc4814d758e0618dc3644d538ca6533a169c57f09cd018e169806299fb016c0404b878c6e1c12169cdc705a6358c6e0831b29b2380246dc16706dd0b4ea8988db1ace371c6ab8d8308460b4c6ad8b871a560c7416f8d5e970f544c6b382991986016c0188d830846198c11e87a529b614ac6bd87070ef235fc27e83e910d61f24202850d27ce35d2169c3bf06320c546958d5f0ef60ecc0e9820704060b4c6bf8cfd1aa6123c01b83e72836538246dc8db06360c7c18b8653170e0b7c6e94ddd802600740a04dd3807a544c70e8e051bc234dc21194db1c2a0a64669952d07d213cc38586f51c212e1e01e95130ef61de470e8e051bc234dc70c842329b6385427e83e92a5a0a6466948db9b8e544c46d8ddd007a09dc2118653103e21cc1f487090e0e1bd43bc8dd309ee3762031c063170e39baa94c05b02e202025c3d51311b62e1c6e38d571bbe00f413b93c1052a332a6fed3c104ed371e1df83c1061a0c2c3198cdd803a0a2a5c3c3bf078253946e048db877e0f04a728dc69027108c2188b8680c7018c6c18293062e37f217ec09b0189018ea94953500c60a5466b406380c60a5467b406385fa337446d80630d2a54da031c2fd19ba018c37386ef1025337614a8ce0902700f4a8983c1052a3374674842304ee207c43983e7091a1244677952f1975018e01e83cf00c609ac40942fd807a0f3c031826b09061a4c17e8813aa56204a031d51307821974331828b00c633725c3c29519b90bf61df83c105fe0bf45c35537852a3322a9ad529052a330aa94d5292a6154ce3ea83e6aa63544c7205529aa5235baa97c57f015613b423d801d0c620a2a9e0c0310856207c43988d30922120c9e055299c5254b4215952911a554b601787d4aa57208413b5529805e39d4248848304ee4f06331842b00b6205c40f88190f921f7c47188c7010201fc340825101ca1b649e048db877e1bb635380b505811ba6331805b04d61a5413b8817103e20643e488150fbe238c46384050dde1bb437480810d021a0c36694830f6e22b446d43138cae0c4a9ddd3bb0d05549e34a8814aa4b0a5c6cc55238d321172a90ca672a3b54745d5551f8c6211e26a0ce6903c23502a8ec35d06c2))) (q (q (ReplayFast.packedGroup 6 0x36c42ee8e789b4b17c42f986650cc636929f7c02102751776ad7881327de1772ac8c8750fd20bf22eece730bba124c2488e6d2b5238b22eec695006a19142f685ef2b22207c40d87e711da538435c81d30ec21774ae453ef88fe56bc01a8e730c8a4fbcab794e0a7df204cad78e7327de11fc73995c9806a191473683790d2a17b42f786b90b4e16cc2dc8c90a7df11fc01a8645092a38b43ea93eeab5f204c6dbd5af1b6d564601a95c89b8b194c3bd95929b63204cac4847f006a39cc3228dc510ea4fbc6d84dc5806a35a47394db18bde204c2f9869b08fa0254ac484972b8200d473986451c6a55bc23f80350192079416f8e029b2f045409d4c9d8bda17bc6e24813902636c464e8e791ce61904ac88e53013a1a4c2458d972b9635ca6cbc5ed0bde207c40d87e71b2d572e7398e792b2257263208276ab4b10c44694de9832e04fa64ec8131a8a32746e8c79d0472506c16182a1053e0e3c6688cd52b8a0c546664dc590ea21bc3f48d9791da032435c81d32b4932764098d451b623744ac88e791ce61e7411c8d97193a506c70182c3053e0e3c6f295c5062a371264ece73102636c473c848b0d260274ac886410bda17bc21888d3124621d43b087e91939365e3208e3f1c4e124421888d310ea21b43f088e3053e37a48cf872f1cae4bf414681671a82365a6e8d5911cf239cc1508ce71ca6012c32d923708fe190404e86931ba21ae447787df0fce03240e9804b0cb6493c20f813f051a059c6a08d9c9ba3012c32d923708fe17b42f787610bb6074c1038e0f0e160b0c37b8db71c6e3742ac8c035005635cc1508ce6aad70b0c1c7552b832e0502726c64327dd3696726932f1b49506e10385ed0bde569a189c43106254d1e33286809b63204c6a295b51ce64d1ca6c8db10c86506aa6cc037005635941508cda9b63204c6a2934729b221d43f485ed0bde1de4a9585db08fe074c06494e1013a36c41678d6caa5717b42f7952aa9b317b42f794d908fe54ae3bc85d6a9b34d1cada8e7327de506e16d8d64a68f3954ada8e730bda17bc32280350ef2175c2ed847f040e4d1c43a93ef1b8a0c6c70153ef87ce10c4211842d1c8a339c7118e66a68f00d46b4c6452a55354633286631aa24cbc6b44e59890a10b41f34e558dee354a725c25b0f820f34941932c9a77506c1f34d2f8be217cc33286631a5e4cbc69d4d4f9a9e326c2cd8afe9c93066c97e4e3f8be217cc33286631b2e4cbc71f4e238be217ccac84da38be217cc33286631b264cbc7114da187f611326a7c5ef1929351e2f885f31b424cbc7244d3f8be217cc33286631b464cbc72548139ce6204c69f8e6d1a8e19d43ce8d4f1caa39647304e5d8bda17bc2d085ad18d9396627b956a9cab122433a80b90f3a17b411882390bde38c42ba956b18da16ac2d68c7115ca0ec41084d4f817212aa6a5d3470dc1351e33a80b91caa3964713848f09ee352c72e84ab0bda08c411c85ef18ba317c2cc859b18ca351c5704d4b8cea395472c8e2709ee123c05c879d0f2a17b42f786ab0962317462f85990b3631949f78ae09a8f1dec1084d3f81724cfc2578e531cda19d469f85751cc134fe05c8231267e11fc11c8d3f29b20844ae44d3f8bda17bc69f8c910b661b1c64b4d3f8bda17bc2d685b90d8e32aa409c675017208c411c8d4b1a7e08346a385752b96353c320869310262234935882111d621dc3b18d3905ae34b4ae6c03504ed572e24495c903ca0b7c69c55c98bda17bc57c8b0915ca16ac3638b0aab8f15d4aa255c58dee570e08a8310ab83126cac455bfa9c2506c47d440380ba199c20154f180921954a7855bda62a1ce2a37c55528dd56ee4558800ab73019495d55b78d26121c2ba8458894f17b42f78779094e175a252c4a5267d56d625093438caa4d0aad9c48507d532762ed81d301912c062f685ef1602325c2cd8c9cab631e743ca82d70efd56be2f785f32b5b02d4353847cab571bdc18855a9892a568aad3c77d0bb556963b085daab4717bc2f9847708ea00543149236ab4316645224a738bda17bc539559f8be217bc1ee559d803611f2a87c03d2a1d566e24783eaab3304540a04a7394e629d42cd89fcab271bdc38553d181d24f42ac8c43d27e94b2e9658134ab1b156c459886cab0b1f943ee53ef87621dfa9d4c7bf0d9a095c692cd2507994d463de9341250b4d1c3714f7d8f7e0f1a692d35110c5345e93b80829a2717b42f88e670a7e15442a58c8a9a0317b42f885551ef905e669286432b0a563469095912b2e345c3978d0927520fa4692872f1a121aac155887510da238c3f0886b2466349439585f10be632f40bc932f1a264fbc67e4179997a34943958d010cca01641418681010201fc07186cf02f24a129d4c03d006233fc1528cbc9a2f563469095912b2e3494ac286432752239c43983e308fe562468b9592ab2f13cc2778d1eab233494ac68cfb007656143218d210a020fa443688e32b224ea2acac31f1a095646690872f1a1233ecac88d0d259e1bdc682831f053e33faac6d4d91a1a5634ac8ccfb0ca61c2437b831d1a095636692959109de347cac2864325fa56343f0887507d213dcac9d4d31a4513be2f885ef09dd564601e82db19fd563e0b392fc8ceb1bd433a44ef822e13a21eec3dd09dd4fbe43688e310ea1f8443587c90cc6557402d868127de) (ReplayFast.packedGroup 6 0xc941488d7885c719d46ce82e30c3a34bc14683251af134be1718d9d0cea348e1498df28c3b19e4a6c8d4509de55546bc42e385c61872678ccf11ab20c9c6df4cf1863e0c746b0461d9b3a0a3426c84230c8618746788d4500760fa443a882104ee35ca678c3df07f619e497e95cf2635187609584f71a8a011c6788d231bf60c5c1908ddb0c3a386a691c0472836081491d8dba99e3011c6ae8d81283608146b08143062a04546ac4cdf840a04fa663c017249d32ce2868c36800300041f445698a1a3982095c12b0ad20c9c65986750a0613ec74092cd1c2532ce33a8e311c0613e49668e34996302442b348a58bda17c40d1856a8ad315a409586751c6235e46cf85011cf60a3c14881250c3f4c0c97e45698256136427d84f51aca364c7198291051e04941fd85ed0be219e4981844d0ad1141632c87088257195c09594bb1cce13d422bc6751cc104ae26c86610c3e48746738125240656a41ef8d7300b610ac2c983d105960994322813119fa24843ec87e10f9223a4aae84050d0214d438a87b7064e0c9409587350f8e242c452850509a2205422b92cd1c11187e33a861f1cd91fce6fd8cf1005a54a2330c28d1b39187e27c8e608c3b080c91d44d98be617c46ce932f1c891056017956685c70a4c6ce42d59ad223a2165c65d0cca198c1658cc72b720b541718cb31ad90b8eadc95c685ab199433182cb198e3654171829105a90b8e19282991ad90b2e20a86630cca187430f865d0cc213643f98d952576014c658802d02e60c7418f810719be363c16a87d905c61f1c1658d5101363622658c65d0cca198c3f98d952576007433084d90cf20254a6c8d451aa20b5418d8d8c8fe71994331866109b21fcc6b684150866562c29780730c2217c42f98679265e0a3c16a831f063602546a281791c0e35446d2941b1a7e348c6588da29a47011c32b94ce99631234a5247f38cf20c5c18c95ca8cc31054ac5852f00e6198c332823f046219846b681ad02f61cbc53c4661882a198433286632b3e389c08481732b16197437b8cb1064e0b5416c802d1aa2077c09a828f0fe636543ed8cde99631994331959f1c4e1984084841502e600b430e861f0cba17c42f98dd5265e4aec66f8cb11b1e014c00e87d91aa21f1c188809b07023622658c6650cc6567c7138109082a05cc016958b0c3a187c32e85f10be64cbc95d8cdf1b1e014c00e87d90fc21f1c188887507020fe46c48da3014656bc71f46618cc619943088679012a53646a28d5105aa0454023802f10fe0d046ca92470cba1f7c6918cde89b317c42f98e46882b198c3328d471b16392469784151b4610c40188cb10cc2184430d85ed0be2178c33a856b1c4e059c27d810907d221ac43a88990fee1f8426c84db026a06dc04180810496015c02a95bb0a29362e3318665047e17c43d185f30cf235b46e494d91a8a0b5418b8cb3265e0d4443f8d8a9b9301cc09293030cc6199497e8d46882b198c32e84151c8932ce33186650cf20254a6c8d451aa20b5418b83211b9249d470344158be217cc21a8414996317c42f98cb3265e32c2ae5d4d905a9571e14c8d94ab17198c33286752b16389c2798da2ab17198c33286790cea389c27a84f1012a34fca7b8d50a4ef08142ec5273812206b2723cdc9265e362a713c5f10be6367c9978e4699bf17c42f984152576107c0298080998f17c42f98cdf265e331a6eac2931b2936362f885f3265e49cc6c74d6d8be217cc6f3932f1b1935462f885f32b15348e0b38140993b00bc02c8c41a4ee0202253d2330fb10f8e08a82e7808e050216ac5f10be635420bccd4529b2025473985ef09de05e46bc8cff093e12942538d6d1aca3604321848109ee0f8c43588992b8e35646a286f72b8a0254a6c8cff0f3a08e496782d482f335140bc8c4105ce129c3ce82391c360c6cae88dda9883351404a8c9d1a4505e673986451a8a02542f795cb02f2127c6ea8c411c4e00f427b87d58faa0fa26eac2e709de1e7411c8e1306363754ae8c2d52b8955562778e491be60c5c1908dd524ea384a620c575012a572c0bc8d450bda17c42f785f32ba65744aaa8c491882576499795d71cce14f47168d9d19ce1204a4a55d99cce143472255d78be217cc9fa55558be217cc224845307b24cbcaaa80650c6a575c17382ab1b75575e023879d047e08e43d181152b8a21fc01383510152065c1c782030275574627b95d0aba7572c2f795d31872575627b8e2c9b7736ec18b83211b7d574e6a294d90be217cc97e8e490332113499782b09b77378c18d8dbaaba313c4719556989ee1204ab455cf833211320bcc1791a21572e6a28095094a3472ae4c341061957062f785f3015611f2ad8c049249d56be2f785f309324ac2a93d19f07c5536616c8e4c95a702542f685f10bde311c5698c4118861ee40db891ea457109c2118e329c9b025468e4e0f84b248aa64ec1792b6a3442409c2690c82549a2eec17d0ffa0f2204ac8130bba3274ac4849729b217bc2f9869b08fa0254ac4849708fe57047398d731cda38b41728e4d1c1e21d43f48dd183ca032264ecd450bba32746b94db78b4e36c62d98c90993b204cad78e2d102636dc7398e791b62124401b8641193a0f9c2188dd0993b1a5404d8491006e32728cfd413233d525e216949728260f9aad7d5a3092a36c6ad887068bbb)) (q (ReplayFast.packedGroup 6 0x17fa9adc49d25313dae48388f89ed33dac2418f689e633cc4833848b1e593cc624884831e614cde2428f72a607006c049530182320c3a95dc065083149deabc83e6a4eb003c0645247920a1cd28e4c26f239148ae32194969aff150c6bf521f8a7651ca90ec69f26890c1e31c83069247191c4914d8b8e3e362a6e8c09b1ba1396601b8e58a30b191c9e051718aa64cda6bdc6cf1af5410e3df93889d0b095c9c74661a63219821a0c25906813a0601b95b29cbb1994abb4e4d806e566a723c6472a8139161de95169c7f166ca3e4e358aaa519a718c257277d389e12c935a9237168448d47ed8bca1fb26cec64b1b3933ae0b08cea9c3716dc72e4e0982b255ea703c03d2aa5380638f94a29bfb0e7ca474dfb8eaa522a6edc5cb28b9375612693789b93097ca014da58b924db26d1c261276524261e7890887f30f3c1fc41af84d206ba434c7c110d1367e09294d8972b17bc5ca4d9d807a0f9a6cac6630cca42fa6c9c6432b49363e04d8695056d36362bf847a9b1718ec31c9225004e10442954d898012050a6c0c46701d613126b9c041033205026b6c0410cae10e49274d698e4e50da6a8c6690cd61eaa1fac65107e9351e38b833c9a7f07142c64d2f84be182268fc7571a3d348e119822b0419347e0e284df0b961632682c69f08f93406337841899fb01a41224ceb850e0d4265accb51f9e0c6c7da4cb5864e0c748214caf99d632bc65a842b236932be6578eec99d733ac6578eea99d732d48ce4cdb884641d265ac431084a473a657cf0708463be2569c6fb06212486129817c922f093412b825312f504ae29d812a914b22942468483230922968bc848722e11fce501813115fd1bae3758133025a2902375c9f502622afa330d21f1512487c29b8ca48c3f0be4196461d8d4e02d42ea85cd08f515a636680e510ca218c3f7889511e64e4407e45118da618f226dc5c308c650943068229045a163c3cd84c68683038ca25934085c71f0448b429981ca1b3425c42918166161423d416f86be0d74544412b8f7251aa073c65b260102860508e670cea3984073867902de19e426c80a1084e14346ce83fb0be235140958c37052a11420b7c1251c99039e073867505221364a7b816e82ef195ca73416fab5e39b40b78e610aea394a0b7ce610be217bc28684f11911039e05084d907a20b2c2f785f30cf248ac073864302ee0254a6c8d4502f213bc1a0816f1a4235f47428e7b1bae099401e86ef0532205443583e708fe120c9588e5685331a3434995c11cad05be1a0867902ee351427794d9012a039c32180a109b248ac0b78d051a3e33fcacb86ef021e143401e94de82df0d0433c81771a8a13bc05084d901ce36741fd84db0cf253640b784d9245636741e882e3053214446ac8d790ad21434377810f09e650e2288c6791a8a190c01e861d10d621d443688990fc2238ca63851119fa33ac666850d298114466a284fd0a2214d41028ad28c3b17b42f783e707d211fc93b851082df190c26c922b1b3a0f442f685f102de34041718299298e239c4398569007a0fa42a48537188515a66628d7909e60fe2288c4f309fa3a021a0c4d907f619e405081771a8a13bc6ce887f06820b8c26dc295089d0b8e9158e670be237c43978569188d05de0bb82951b3905de09580a109b248ac1fd85ed0be219e42278177052230dc29e8c3a852302847334177824a0284118823f034e13641fd8679089e04ac9158a5081cf039c33a8e3081cf039c26c80a11c661434095922b0be230dc0b7c4d907f619e422440e7814238cc26c867929b235146b284ef1c6214343228e3309b248ac6ce83fb0bda17c433c829519b6113c0178c43186e15242a38920814305bc71686611b3a02846b98325052637c2050c4d9052210ac33c81791cf2195c33c8d45267e11fc724809509b20a4402d842b0cc219d416585e31cc237c46b98cb51a3a00bc90e95af1cda394c34985752ace205c40f87c924d61f7c202845f19fa01fc28880a102ee4f94073955c852352f4673428fab062bea0b7c28f02de367433c82e329b21bac148832319a90b8e147816f05c6136c192850f8646358226dc6791c990a3e0b782e30a1e1fcc30f88a50a1e05bc30e82e309b2108c32182cb025600ec08483e910ea21b43fb88e3064a1a0c14784da914b17b42f88d45033215aa3f9c4d90846190c33c80310dd602540bc8cff1bfa34a2375c03109b2108c321812b1c0254a230fc679197a331419280948a1f05bc1aa861d05c6136421186431b3a0b2c33c94d9052204ac01d810907d221d443687f70fc2238ca948683197a4b343f981e109b70d9c09a428f8bda17bc0e995a719fe07846c0416f85c6136421186430cf205bc01e84db1a120a3c04a44db82de00f426c84230c8639246a2828f82561f520b7c2e309b2108c3218d9d0cf205bc67f94d9052204ac01d8cbd07d221d43f08d2282df36740b78d5d051e0a44668428f8cf2025409280730c3d05be26c84230596190c33c8095006604ac1f4886d11c61a0c34087b710ea1f8443588990f921874084852f0bc60a3c65788a5198a016caae8cfd080a360c366816902de143ca3580e5120a243440688d90aee1bac26d428f851e3672691d58f19f9187617186751b3a347c6918679012a00cc26c84230c8604ac1f488750fc23674019952919d6) (q (ReplayFast.packedGroup 6 0x4d62a10c5632841596e1b38a3aacb30484276557baaf6272c1b38980aaf70d8c1b2898ca9170d5c58f5455a8aa522c4e5545586ca5152aa9d5530c1d26de02e957a936700fc049497d936e25f41b48361136526de4e5898d06ba26da4d1c3a30742268ab2bc41300e1595612f860e9de309341d08ef09c6b059ca2e8e350aae153c61d5653a36247bc24191d896e314f45b856518aaa150c5b7564f881a01c2a85c0132a1559361158350ac5f3c0cb17915885eb03a417a546593ea0d7c4f852158f521e9c3d08353048a4854a32564b87362f22b24c39b177d48563d487a702324852b23d16d1eca12448a15645816258e2b21c57122b1590608b813cac7f145c226563d890a3fdab1dc6f7061d2ad655a8bc707362b1aae8c7b90f763072adec59b18311fceae887f29de31eec7784a2d945a0d7c5244837ab7a20da8e6cf03239a10ac8f6551797de31441b48a56a8e7545c84a4ee79dce10b42198ee09dcf45ec2178ee8950346648bb84311dcd294e2a78543186d15365288a530a6a29622a0ca810a82155c2a68c8e950351cc53c8533150158e635082c0ac6f3c0c8d88425239958d62cd85ad187158ce2d08c16ac633c0c8d8843123d958be0b89006ac47189cb11562d93ea0e9c52655d1aba204cc53c546da00240342418fec98372b2c2cd8c1a9f0351b47c0562b99d60c1a55cc39507420e8c55c45dd829a1772b14d43105f22f12b13c365173d58963dd87bf18a12fa62a8853b17d1588e31486d697bf06dc0da8bdeac4309341d0960b27e6079a58ac3a107462c5255bc3a1072a2ada55ac3a1072a2ad2b0cc7a90f361e9c3c99618ac3f1a7c23c561d814e02941224f8b80260054077451580d210621fec71507fa3e2c28a561b889a114c2b1841cac3319c4145557d8a8e55f2538c53b14e1585e09989fe9c6b38d464d854d189d4b7696e8704ac2715542a78c0aac0b0d84b09560186d258023fcd6050ff158062a79600a67315242d69338ac2b06dc113480b8e82169c0db880aabf3053438a854f06ce57e2b09c7af0492153c097948ea86f1c5ca1b54ad8b5a52b2b08c3a12899583e44a8864ac1b0454a6a560b849a0e841e45609aafe1762996c3652659581ea9b93e4ac0b06dc3eb56038c6618dc36b54978492525c1e45601825e094c1d285b911fa525e43088650ff62024a4b480b83d6202c8e9548f82961c5c35d4801a91e2002affc1b5073620baafec26f04e60d32afdd3150e6d52b612485fb119a232c3fd8805292f525c0be5337a95a1d0c1cf89130ed121562dc8dfd073e06d442a51878cd21a2a288c6d50a2145f68c3933722f9177612985dcabf304c435d508186ae42022eec12d07421772a4dc0470279406633d88149e3f41ec21290708f071bd4384473ba032526c78f47378e761e0c39b55f7838a0832afac0ef048957ce1278994aafb1ee42d4957cabe317242c7535984b60e849ac55ef89263deaadcc52b2b721492af6d1ed2362108c8e653a1829a4e826d0c0731b41576e48388df2bb557ae8ae95e9a28e108c89d557daafa17da9b9c5cd26e51aee35d8734abcf1ee42ff5339a67217e2af2d0e70862436aaf1c16506a557860a98512abbf065c0cd8452abbb04b40988afca6434c842fe55db8ece1e1c39a55d99d2a3e542188f78abaf04b40be55d380ca1312aaac8252aa957460b3812d0fe5573e3d985ab0bf5572e2678512ab8f571c628854d193d571e2ab854f187956f61b4835d177956cead9908aab77157c6b455b982be13b27fdcff11ff6108c80b55b399b641a23edc14b1a8d1f2e3ed87caab5f163c2c481c925e54d662d8935910d156a638a8514ab4f1ef42ff55a58b3a305aacfc7bd0bed566e2e2858ea1030e848404f8b844612e23e7cf8b0f9d565e218842b20c9563e75a90690862422aac5c03d07d5345e0178d16ab07102436b5215823a09127add2151ece3d642418f5aa65b0e84996557b8cce101aabcc1cf038e13b2abbc16506a15496a928816a3ab00740494f119e22472c21291d4aaeb0ebc3bf5533807a54caab7c42523a155563339574aaa708ac29555418852473aa94cfc3063e429aa8bd017063e447aa73c11d28c9537e45c885ea99f00d4ab782fca95700d4ab78002a47b3abc18f8ed48307060c75641f1a47a117a0f7c1ef042e07c20c1c31f1da505fe0c1821902fd52960da81332645528e0da9322a92f08740f5548f908e351aa45c35b136551f65248367184551ce29f854b14e14e8612993a0a8cf01140494f39a0e63ce42429082a0cf1ee48334a87950e2a3464f854919594e465258c1f0a92303a95cc1cf0721031e063908320e6120484c4083a572020a786c56506dd3bee3dd825327213bc61e495370e712a1e7788a870a8e29da778c5550a9e32623e7cf0d1df63bc20dec1bd0f9d51961c18310a8bb38d4a32543984aa155438b87b92afa17faa1bc9070e69509609889c6a80704c419853e58f5e1cd29e0c71702964a1a9dfc7b904aa15542ff48259052209493d53b3891612da840c25b21014c0e00a9302a72351eca5583c8a71f00b475847458e8a117a004c00902754696215843123494cb6996928310d142063e093cb10d1419e2a895bd0bfd032e3f28826818f031c837848720cd031e241848d2101000e0658003018d4e26018807f26f34ae4469536da62a) (ReplayFast.packedGroup 6 0x17a42f2817309ea156cb928899116111662f585e70d261162a81c5eb0bd2540ab94c09d08b54b969729724ae4f07842df57258bce17a408484d6ae47116c93588bea61f045c01343d787ae0fb498757218f92532ab8fc05b08015c7605580daae371bbc26e5719a4c2027c15c81b90f8d1a1639784330d095c5e349845eae2b00ac03f571391025c4641084148627199402c886b062623e69199448900303a447c4105820a040c0838800834302d40d0559780de5c4a906c2610c1143763c984c8a1b348341454ec3a1b243742158ec29e3f5c44acb8f1eae2719dc20c57119d763ac42118eb2ae1f1c8c295570d8df60c3237cc6fd0df21eaab85c71f0f561bf42965709891e364ab83c2490496260ab82c6f30de21eaab81c2572df54c2e32c870a8ebb1d74353838e9bef03a49854df59bee37d4122568b8f825a2a453c64d0d15144e097853702fa229c2895701900a217c1e2568b84b65a2aa23c3cd044621843fd9446acbb1afcb2e56ff8d9a1b8219ec25706794bc612b80e50f7e1b3497856fd8e2a150c39c525b8812496c11d84c8867b4d8407e42fb85f60cf2b7dc7152a6956a60a685432b51511e12894468ffb1ff4b4956f98f7a5212a98c7b906ca54c409547318f6e521446688cf120e23cc39896f78f161b8ab7ac52100da106aadfc4912b7d5bce328924eade31a6c23e56ef8ce61eaab76cd510d155bae96c820cadd3195492756e78cb6493a1fec53f07f95b962b28608ad9f0a4cb6756e38f7e1ec461356e18d9e28aa3a8c36d24311d3e1ce83a31785174e06c85d104be1c1c3e185d307621b1c3bf82110ea21d3c0e082c10e125b7e13d82e8a943095c1e55269aae21924934925688eb19fc367847529415b7612b87bf0ad20f2a419c6cf05e620cc515c7b7145523e636893d32d920bca1fec6cd0f6e19fc37188f911fe22ac1fe56dba6c203eab6cc15903495b1eb63900aadaf0abc15681a4a37b471c27c91bc87fb22541fe56d58dea139ab69c6330d155b46336868a9ed719fc39c48458ba234ba39bc67f0f6e1cdc23acf6b0dc50fce02683f284331a8c23a42178432085c42251ab90c22174423884f23560cf2529c7b714a55b3e14a81a4ad9b0a4c1a953cb8f76096c940855127955b2e9e893d32d93225441c40a1814239ca9c3c7bf270e0f1ab63cfed08463fe2b5fc3d92d7d5b163de87b318492b0e2d6859515855b0e7b58730ad8344ec216915c9cb3190c72c509b8c96426ab50c2052d4159961289664aba31edcae8559b8ea6566a3edc3610fb54e76368939caae31924ae653738ea64dcaa2bc7272aed38060af8e009bb71d6c6ed4c47875e515a621c4892ae130de61b8c43189e14c462356bf8cde18f2b5ed15f2d773d74248913aab2356441f34a71891e3d7229ec66114e214f464d4a71a8de29c2621cc370a8e310a61bcc3b187e14ec61b51cfa39e467421391b4ad7346c42478f90a39f108421691ce8cd319a436b56b7881235a2b5acc0b157e166c60456b3918221ba7c3c4811f0d5ac62d285b119215abe5948b39072e2a62b56c03b007a3ec2acfc54b0a7e32326a5c7bd1a96567a9a4c7bd26921b82480c9012d255aaea38856aa1a31a4c34a90d0a92f04bca4b5339849e04bc99c4ee78922248a540cee715015aa648093649d333a342188f589d273a4c2118e9892032404b4655238146548ab53c05d1021409602c805b2049426e323864321355a9632286490c96472ab51d08d090641fab50c0472c815a7e2a28bda988714d4621569d8ae2159c0ad852cad3744ecaf2cedd08624572763d5e51d8d5a66772918f086245ca512c35f14494a6e25d929aad2f48840d6408391a600c404156598e025962b4ac4bb0959533e01c8ea0a17f192ca67454d80b6016485f45418a821532b44c5632545584e2cd8c5ca91f151c5705465834a06ac0ad8566971b0d845c64e3586c2523a554ce3515514db69b68c74a8bb094c1b49692a7234e44b099688a6db298c2a78c5e9c6b0da4a324a53ab4e19fc9424a2b8cfe1b8a2a6c54d14a630fc29b8c4682df05bc9b6836914552956a2e8e3514aa29d42a58a88ad271efc1e656918c9654cab44d689148d5a3e1af836914455a363df86e0ad174f2c9404f85884a3e12b44c54714815a1e71a945d148d4d2e3de934aad0b1984607961314814fe612493f8ad07096c3e085ff25064d7a29ecc8f0a7a29e2b40c7bf0dba59fe4809364a63351bc98c8a7194e229d2b22cad70aaa27daac1c741036e169c2bd4aa995520d74501536d82de2eea952c66f2b05215e3dc853b26da04aa422c8451a8d1e9e3d487a70d420b04b2280ad0489212e1dc871706b60be446e884b10ae46b66a391ab843a0dfa7bbc2592549243e7bb91ab121e124c24791acacfb59f4a3152a5818616c4952567daa6e1cdab3ac5572ce959ee1d389ccacf3482ca38567780ba0a12b3ac07b02fd17762a185dc90a31b1c3bf484590a22112b39c22b0c154c3e987863cace310242964acb87360e74565499387420e544c95129a24a44d42419128acdf1fdc474566d81ca038c5ae566b807e036a405c3a71015588eb0196230e1159a63d7825706ca52bca9b946aaccf15840d4566584a609244ca56638b322b0a875c5a90a0d3f567ea90eb063e411ab30c25b0bfd597e2d6932cacbb1b0c31e53598f82))))) (q (q (q (ReplayFast.packedGroup 6 0x1832bf7c2511c691f2e3e58080afdb094cb4954978f760da4a4b474b91b21d1c3a59258abc3133caf05267a4ce4af2a98c25b2a6111d63db847490d30e8c1b28868a56f096495b57eb84fa37dabf4c39f264946ee27a91baad531b34b544fef89e23fbabf3c25d041608cc0d457e58f7e1b8abf0c2612fc15f8e3c8860eafc31f0c30757df89ea14048ba5509aa125282beec0c3068107ae12681b703d51da63a087b50ed1543e11c87aaa37313e428191b8a3c7070c1c451a98bd2179c26e4f898c96543a7bdd1e31f1246a42458f7aafb70b7425857d9a3ce13ec8034f89890612447c457d785160ac2189c3131b255f561b29702afa749741f45379a6f20202b3bc6672ced5f4607197cf84b203eaa25c259289617f2be6c48323b55f2e3f780fcaf93056c2934a538aa2294abe3c15b0ac6149a707c0c31c1d47de8fb84fb20355f1627c84f71d414686130860c8c73471c779842b234118b631c862d0e115186ad5920b023a051279cc25d28c13cc67988f38abef0974afb57c38aa2151460757c187564cc2bdfc3512f7b19cc39394fcaf77165c2d885a915f1396e24884851cb55ee6059847cabeb5874afa47d58c961f52bdbc9e113b6151c4ef57b5abba04cc50057b3a31a45cc2478f6caf63120c8a557af8b920512b52c6f509d911ce0758472a1375a9484d90730c8241c23eac03d0fa95eb6526839d14612f2e1d38bcaaf57080ca4d5533aa663e52a95c0412a5541167dc831d20895ea65fe854717ed5e9e5fe853b17f1138e130860e87b30f64207815f0a52138c31e52778c86199493b57a58f86173c30357a3819a4fba239c473098d126e24d94eaaebf1de4baf57a1a4164902bcfc24f0b3617f2bcec5d50965579e12c95e68dbb1d9496186dcabc71c9caf1519f8862467c6c9483190625372a89c6652a25541e02c9506af3719dc149924105155e462489791220d5e6697686828b071a8c2c1847aaf2f1bb4162838caf2b1be427657938b0a07dc2ec579188fe5e4499f8fccaf2311fc07384932082445c19392cd21f55e3e022923eac2b1bd496ac57f09d912de072824d076e17acb4993a910ca585425b527384c205641b69272896f218c4798865112a1fbc3df82572dfe1b340728641096e03ec34980bb0d724924b8b4f6b8e2a14fc7b5526d8d9e49b4963482b8d7220ac96a5679acf249021bcc37910955e3620f83f0af171ae4b9e88f095572ae45658aaaaf1303641085787813a079424480c8af0b0a7c0d653ad90ca225436680e5275a039443288630fde23cc07d96ff01721aac25753d58be24f52bc1c62b0d910df60da837c8a47148c20e5781988e0e343ac870aa61f20dc546421b80824c3a07fc439299103e607c821b01fd5bde3db886110c6241c47996f70e715bc61dd814b101922862fd85091142232aa54c0e52951509e072942705314cce313933283730e740dc56e78d9e4a163de92852df116062c084e69fbf3f7c27d9144ad4f5964a38566f8886501aaedc36506c6299a452c8a5232154ce8da849123e9549634d847a895712acb7884b2a79b12448465283a5064f34635853714cd4f3629a854f14bd4a0e52e8c5b0a86318a921c6310c521a2a8d6c36507460cb28d5d3e9041537f62b28d47812206aa141d2430505244ea6e9261102e55c247ec03303be0322429c25304ae262a425c6950d71210e134809b0f8d20f602796e68cbf099cb53433b8f6a0d9447e88612bb6217a195c4992e7d0896325842f2a6508863228415279a4af210bd52504ed06e61ad82f90e2e1d0c3d78843107a2414489861f06564f9439987690ece13fc320821710a637f41bf82210372212c36c865f007209dc40f88190fea238c09a85570d01085e3a187af05f20d6c42189130ece1da42c98717120a1ccc320883d0c3e4f9427f852f065600e48d5821711fa211c19d87db1a8e1994112814f10961b648d68c0b241a29228d6c4ff0b66154409a966f0d01085e1ad82f9042d210e421884f235922e6b7c92832d2522a60e2825f0b8e083a1f1cc4703864b9c1f1820e8ff322e4454417d8ff205f2bbfc0d909655ddebbc86570c1208a4a779776aefb1bd496f577b8b8e34babbcc7c30b8a181abbbc58d0f1e181abbac5c502895d5e2e4846a839b0734bab5731807e5cc2bb9c15b2ee309740d356b3ad6616fabb7c09108a55db6b2c8822aed70aac2295769886a5d72bb2c6f30dea34fa9ccc1cf273213acbb25767839e5d963af838c9233246443383caaec7195c8ff57618c5e18ec381575f8ca61b22baec65707e15d6e1158608a4b71e4c3c8925aaeb31024a1087a109855d5e0e48026a7e7149c292823b0f4213221e4d3f307915d5626184c50f4208ec2965753846a1642a0fc4c3098a1e6ca0f5399839e4e62ba8c23509891d5e3ab875b0c795d3e026924eae9b1e8425d852cae97157c61653ef802a4fbaba4c66b0e3e18f2ba3c5170afe363431b84e6ae8b230c2df54ff806e5ca444183e68d3310f4a7f40a38bd6179c051869908c15d0e2f585e70bd21794651840919095d063e18606ae7f012406d4515897a1452b9ec8212ae15cee2f385e50b961744624487791d621dab9cc065087a5cde020819901255cd634a936aae5317ac2f39728ae3b00fcb8e5733855e3362b98c0ab004d5cbe053923113655cb63e48400ae57) (ReplayFast.packedGroup 6 0x6dc64d82ad08ae0d540928c770bda17bc73980950e565884b5a4af998ee048c11f8231127606b41aa84570bda17bc6488af9049e17bc2f88c890bda324442b8c94927731dc09f4123a97a4c6c22080a104fa048c7248d9f0561048e63894bd04624c6c1f785ed0bde31dc49d84350882028413e93b7047e08e433a865725fa0694a288123004e14bc694829f08ae08c411f81a506aa351463b85ed0bde5ad467d81e115f62bf445c899a9a53034463844578bda17c422b84f11cae34a473384410acd34a672b845709e213e46a294d91a52399a72bd5d508ad394e63885930c9e1c2431b84b32b8212a26dbce7306260282580cc771ca636dc5804e538bda17bc6558e530b2a167c5884e538bde17b46558b0b0b562c226dbcc770bda17bc6db958115f536de2f685ef1b6d38ee02b87ca9c5b17b42f88c370aa2366629f8c8a9a53028432b8e492976366263bcc771a3b0ec43834c7798e2164c11882392f1131c62c9879d0f2a17bc2f98e2d18e21dfcac38d1d0cea31dc6944e2d9a3a0ec46384cfb99fe565467d4e1babb630041b38a3c9a23395c2ba8e7a98ef08c411c94f126860832638cd110bda17bc6388c6d18ee167c62f4d299ca63984ab48e2c98e334a42d5859518e134a6632859918b9347668885ef1c362b9657285ad2c252b96572859515c134466888e53090238b46948d111ca61224a788d1c9a23562468844d980b2016c26c4d299a2239e42438e529a2317bc2f992b12b4634a471d84931a2134a6246848f1a51386e2f685ef1c362bec573859d1611386e2f685ef1c365ac462f53138a8e4c4ac22c3bf0bda1f0c3aa9606b0870364109567d86ce59f2c20d841142215545b558418a8e152450d4c878a9e15246435267a4ce532ac1fc41b195d60f62d793aea9035204ab8583b8f621acca5847e38fc65382c1cc415005e205c40f92330fbe60b6aad833330595cd6bc897352ae151160db9444b06f578c1b753a18a864e82c1ad01520223fcac19c0e30da160c612c80e30f7a17943678897111e20ec3f888c911ea4b1c17980fd01f65be42fe94b10dc6016401584930d2a190421986b911d623bc93092330fbe1f9ca6e955b010253840da96f0b05f16c4bee53e58a861c541b393e4b05b236c04053b7847e090c0384f7da442069a67ec06d19f91d9e3d883650ece4edc7be582b839e1d7ca4984eb071925c61b28970b00f070cc03449f893e11ec351877eb0530974982820aab2f03b401352c18efa1bd4abc92f48da3096496042f58da20bd2ac2d6792b2e515a93cc0fd01f6016c015809d010256140644a2b84a201ec93c8a2aaddf0ec4109565d809a52fa412c8252ced54f6016953cac0f19bcb77553faa7e1f1a3fcc7f90e3952be1b29607295d18b6316965c843718b410d57318c5a5cc23abc62d0ead5d263169748839b18b40e651ab8c5a46aa9f4c62d27d14e7e316939ead2f18b4b4b53eb8c5a4faa288c62d0a214ed631693b4a81318b4a0451c98c5a472294ec62d2539488e3169222a44318b491052258c5a4892013c62d004d18f6316863cadcb0984b724025804a00640a050b78916124485b58278b1a12aaa87c2372a1d60962b58450afcb095c1e6513d874a44f2affc24f2bfd5e6e36797e4acc301bcbcd4f6b8f6e3daaa7fc48529fd22e612d88b885f7053c17d45dd8f761772b15c63b2c550c1e31d83068dfb1f04b3045238ce6148a2c0c6fd0b0149ce2b29272abe31d4caf8485384b6214a195c0ab06555b163e096c488e71b4c23953c187764f02621c4f918854c861279320a86f0d6ca1b45dd86d21772778c3651de158ae390962aa8070d9ca01521f8f72487a183c721060d5ac62db96b095970e54565564f81da593ab08c24d2c213bee1ae8efaa8730d9ca1c5823a21a5e447a5521788fe084c1089217267e243ac10d3770ad5607e1b485552d154f163e193c4b03b18349afc22b06a53ef618d8fbca5574d7c95582f2b03700b43e558198b3615f2a22c5a728894a1e01b94e086ef1aac1744339abc615aa19bc377066e0ce494355cf87264e2a4bcc5472b9d25c612b86c892df039419e493fa082412c18c8fb0927724ec4bc8971128124ee4b7893f0b2a24ea4b7c59b0b5a25ba4b8c5a112e115a612b87bf0ad1605e12b9692ad53578c2b6516188860ac2488c2572d511fe63fc8910a27b169c3b4462f8c7618bc3844fdb8b624eba7ebd1591fb613cc27a8fd69fb745847ed8501227960563dd833caff709542a485fea90f5feca4358138a2e4dbac08c6cd0d91603e102980d81564e32c05d7bd26fd601e1d7820eb00b19943228682a59700ec965410980760424965d2cb07d158deb1b9807300a108477c4aed87462bb2c04c5b305c5197e333865eb00f3bb4c02c429085e4672c01c695300300c44914cab8b4216e42d68caaafff3db48c681e11fc53ba6127824d04962722692c5910b161d4c2f046c98f7e3492326c64d0d9124864908ee1085645ea490c42508463ba22b4c5692d251ff612987fd12415ff626790049d575f1475555e1885644da76fc5a905c53b6e76d84231dbd4526212843122911c7638e95e0abff16b4aff57f98d9e5fe286fc43121bd5fee91488bcaff309f41795549876e06dcaa4417d8bce05f2bfbc03126f105f6097817cafeb19fcb7357f38e2e0d7c39a57f18f86)) (q (ReplayFast.packedGroup 6 0x20ae34a882a9a27456c895876322bd34463ab858e988700cc6214d0d9a1a0c9418b8fcc9a1b3f6418f90f09a13401c843831f2229072e0e58cff838e009a66ac047030a06444408cd501b607cc29c4cfd816611ea67dc35d06d22eaa678d1cf2bd933b62a9968a8eb708b49d244cb87820564122446f88de1d6cba984ca99cf152409883630f820e84a56469da6121a742564cd58c5e220402393b501b533463e185c50c1533363e185cf0c153316130815b2ccd3306325958a80d701ac0338244997b00840a04cb98f3a32560f9824482bf14a496f815f0281323e058824498ef11e423b86a30b1931c6b698702812b025467e4bb3812a581a5d8c0952e192c0604a95f495f30254bca4ad3812a3ce20c7c095031d2a9e04a972e94e70254b85490d812a2b4a482c0952dd9220604a961c8df3025437c4813812a5c123d5c09521b11e7604a8d888df7025491846bb812a354233ac0950df519c604a945a8be30254a3445ed812a502229cc095254d143e04a867089b302548e443c9812a1eaa122c09504890b2e1d881c50b9a4fda153c12f0a9e38d2135c24d072e0f24993423f849a0e84b809610801302540f980088473003c00280c4846300d40198fa8841314e464741799032238c72041078d0e18f2082c6330e1102862489690812b1aec10482ab0472041c0828e6d014233546628ccd064e1bdc660811529aa32f49fe809481430a9c11880a11ce6082408381051cda05e411f80951a8a39246eb960d1a4108fe33a81070bda17c41938e131c2e4c6c2b5850f083e059c32b826b047e380a0bcce7309b208e433a8209020e17b42f88d591af205e46be802d263615aca28841f02ce195c0408d65047f1f8427d887507f108c61538e730472082408381051cda08fc6ac81790dee04946a982310c82361a11fc2a71ce6028421984d930720822118ce73086614bc26c82cb047e17b42f882311a8a069ca9e93192f3117be279842f0fa913be27987d4854f0ab4104426b805e350211cc29f041308246f841078412041c18e831b0472357415194d884730ab40bcc1051cda19d42f685ef1ce653646a28095014235e47248cff1afa53dc1028d65027e1764279842d02ce065c23f94951989041e17b826b04121e7411f8231047213bc09281070d76378c678838d0cea0a947098cd50dde00b41538e7301420b2c02c88131c2e05e40d384f5086602043ec923328920be451a4813854a335402c82cb020a39b433a8e1307aa4bf498d850529a6059c20f86371c4202043ec88132a7e36b23d1c4290bc51aee08292cd1cd913be27786bb1a891e56009942c8d770414a0d8e6c89df08246f186bb1a72392470b81051cda13bc70985ed0bde39cc04a80a11a1a53dc1028e030bb204fc21684f308fe059c0cb949519a91aee10482ad1bc5082610482a301420824a6c8319064609f41aa86bb05ae36fa35dc1051cda1e8c11f83510f3a08e437b930b061a1df4ab5450f820a39b496687090dee36fa1c0c0410122365a104c3550f4608fc1c0835104120a5c05043818412028432781051cda0d5435d850f0efa0e0469683172b2634ca1c0c20901421aec0828e6d06aa143c3be864f064a0c64ac98d5884130d543d1823f04fa0d443ca83550a1e0414736877d0cea17b42f785db1a8a074c1048325063233fc6bc8d5900661bdc3859543061a195c6c383811aca355427d95be8f2b0d543d1823f04fa0d4435d472b8082050a35dc355020a39b443f941b1b76356418a8d608a1f143c35d8d35064234e235dc325064e378a287cd5d0a1e34b22f9c66d0839178e28683eb2a36530222bc04102750fae286927a84875cf4440417999aa05cc70b41238c8600ec1f54105820a048c97e817906aa14bc22b8c770bda17bc1b696b504861eecbf9890d10ce582c9408afa82471cac050827d0f4608fc1a882430246115c2f685ef18ee0d5cb5a424388ae31dc2f685ef154e2ec42cd8bb2824704142f685f10ad6048c6f2872b014239cc22b8c7108fe059c1218cd108625252121c1670e5639cc0918de50c8619d46f9810508ae388c0cc8de71a8a108c08481e303c2378c16e8d08820b1cac091845718e211fc0bc81050bc629cc3958105014209f43d1823f06a2090c11882391bea17cc3ca81a910fe367c6eb83171af917ce0bc845718ee17b42f785f28bc7090c11f85ed0be208c411c81ad0a7a38cc6fa8db719d904160bc872b0142099c73982cb0246115c638847f0bc60d541558d1315f238cc65c8ced079e0fe4321805900625254435886d1b0648cc47182512ab6557c340814b0e2e038c3db86bb0e6a041448589050f8e089c954809f258d2be615581790e56048c22b84531c5929ce2f685f10a7a0244716472b960231c436381231ca505e622b8c770bda353a091c1791a8a048c733823f024608c40bc872b034e1e540b98ce68f2b115c63b8a728e570aac0bc8123047e17b42f88231035214f473345f386d25ad20bcc657160231dc63885930f3a1e542f785f3024a0134927841f0e5652d40bc877f02861c24010863708fa0b74257472b809a048c32b84570cea31dc2f685f10bde17cc0a1802115f21c2431b847d1a221cac49dcafb15ee14ec57f472b824619d457c85f30bde31dc026823f046224ec0d681430042195c384863708fa344422b85ed0b36) (q (ReplayFast.packedGroup 6 0x374c8434a5194a204b456856e9add23672b01d60310251a8e34f86a282ff04b40bf574d892a48fab97c57f09d15c667bc8489234d0b5616a98049ba75a448d847a7898a130c116823b0f4d29ce3138dd28dcb1b9453957179a0e12446ff56fb807a5bea854cf3b2f2242a2b87c4c90d6d5c368c68f9303be4022b85d5b90a793e6e7cd81df20295c16ba6856aae031734109469d8c6218a431b869ca61f00dc98756fb806a00e478c56ed838602c2b69d6d30dd95bae0d097670dd95ba692e8402ada75d9cad654ab8c8a52aab5cc22f04155a3e28884c8a7432fdc6318a5d18b61eec9d05667869a1c8438152398c6e5e0a7f3cfe7064e0c6c7e84fe7a2020c7c7f341af835e48e4a7d56638456082a153c249054d4e861b493a0ac7b14d4bea410989f60422aa4c24d2a912a9e0528aa6a35718bc8d555f584a657d2289c2490a25379e1b38de6ac6b192442556278f765fcaadfc0372b7d11be369846ea70705749c153138f724c4aa3fc03d28fd148e24e980e80db01b4291561d8afe1254314847b004218ac2765613811e0224b03c62f004d143e13e850ea85717a4a155509849654220bec24902f91b763d886dc8507099c14155498bce5522afec1c32f012a9e00d8aa6abf709a4b8c43e3875e0f8aafac5352df5144e0a68512a92f153ca4b55ed84ba5baa9f5c27327d5365e23f8d96a5674acc8f755dbaf62457a184c1c70611575612e93111a810f76abf83dcaba73efc18f90a2ab835e9c600558baf523002953d2a709595626ac483a32b15427e84f826f0695568e8ed8f93090a46ca709ca3d17ca384c55e52d397d62aec9698bf2ab2b412c3ea913aab170e9c562558996220e8461055798e0255e4905539fabfa4e7aac3c367181d42061b2836314f129661b18a5897132e241ab9626975755acac08bab18024204575558186ca0d6c5c5556b98ea0d945fe4de3a2be44ec246915a82df05bc6f14a2186ae0d8c510556989064542184c62f06120e3aab1c11d0489430686090c89b3314ec62f48a59b32326a063c8a50642031a559cab307420e6c5e24ab3958a0e54559553f996a54867f2905d063e43faa8ed6b923d5546e3d78732970b0e6c5c24bcbaf862fc42a38be686130af4184838c95972b2c5e551a5956e3052352c6370d4a46941e454d9a44a14a212ac255147902c605882c0a98317d461b82098a8a15441044e13825a384aa56d2250a2e01c2782cf05236610c48f847238e460f2219dc3a3067551a60598476915b1ee4afd93128e3b22b438e545b90264ff2a16c79b0efd506e8c88f6d092245ca1e3c7bb078d1aa63cc86a8a8130fb4226450f80c6143a701cbb31d31103e20784111c054fde0e6858aa7ab08cc05b9222a76f2b946368c5f0b422b9a572d7bb15c94e962d2859b185d4d0e2478e68a63710b47374a7394e65c3c31e530f80763c4a538ca7122b513962728144a5fb011c3ce4b0b8b2a2c2a95cd56318c54a9e23e8585096549568e891b7084647d2860d0b9090643022c3c5870bb5197e1e8865ea4271c9c2b54f699ed2122c9095231a26a3d5c2489124a39f30bc9d78be4a393243c70d51a58cd61ca28c0d24106b145be03893e880f301e4b3b4b9f9c0a0d741b48b9ea1bf2f94b458c2ea1b3548467d968f147933ee67d951ca13f1c941a750658e4a4e52801c04d2dd138060da93209b171c941a943d99b160f647004fa9942e59445bd4f858f6e1ce27bac131026627ba79cc8130e113c96327877112093c6e564835b15411aa635497489dc71e647714f119aba4c0a77fc5b32cc53b8e35487249d931d7c95c4ec58f321aa2761d5dd2f6a29da756d7a110453a6604a841a9d2700840774e7b90261c24313872899bb33741874e79ab5e139a739c799070a0d3a736c5632ee5395e72b8e9308623e12733c63325e5398620d87ce9caf3dd47bf842b1d2130266048bf70b2e302a391d3d50e4618f269ccd39183d394e7299065084e41c2729c42d084241ea5cbcb97184d129e25380809bc72e446f18c1e9c932fb403d8a469c4709544c04cfb99f6388a719d63d200538b678c8f2509063c6a711c361171538866068a7706ba2ed270bcbb30831384e7098ff51d5a10947fe4e139c2610c42118ea29c273a842158fe88e4b1c94390863c9c071d5c0e6858e8d471a8c1e44df58f6e1ee46264df3a12a41b421190769be33adc84a843120d9379e2a7813102fd37968368fb50a06424a5c4cb8906b62fc26f1c361148d375e12e820a963f2c7c1ae8a1a9b7f45cc8c7842322fd36ee78891a51dee108c77f4db79d8636dc86f8ec49b6f108c2128ec89b5b30ecb1a8ad09b0706240ca8244924324846c1916e9b3f3a647b24d978d6e4a3a5cbcb9706c22932692cd250bb1362611a822d041d361e10081f90489360e8c084311dc535f612e889e86130c2431e4d79a4422b4a6b2c77310253586409863c831706740c582448eb31d641c64d5d831a067c1224d59a7d209126aac115004d354602f95d29a9f195ca774d459a8a04c4099897a9a8b2614096899a9a83488492a49b5936a275c1af89c29a730d6c5c84a2d839a163241bc837145a4c3a5d7cc0506ba2eba69ac50d0aea49ac44c9717001e135a699d2250a4d07c634981f09a5b0e0c1c382e88ceb19d41874d2984ca099c13490270586427a690c6a308f9) (ReplayFast.packedGroup 6 0x8b4105535fac962b22565d631159610b42198eec959746d42178f0694735eb41ca83a314712ae618e8fb095572aac55c8acaa68712ec22646d78dae0f22964c0eb2b2d4a9603384c89f572af41cd8bc09c331f548d84aad872a2ab2182c305263935965f283a11599329655a8ab32d164d2c3678b2107362a525ead0fb20b5162638387730b121de430382df0592194ca28931d0d7e1b1c15597a70c5e0b841aa8bd50de21bd41568ca5150233ccb1b96311aca580c25d8a552b464b7cae0820917a70e545e94ca58c0e3294a8e90de994b30dc9648a5497ab194c38445898e0e14bc329945105560b7c16482db05c20d5436387790ee64c7414982ad1f561c2410a8ca50dea066c8d096ef2d3a162411b8e291a324d0c0a2986b276e386484745898ca61c2437a87730eda1de46b296030d9612ecad18589276e5fccb4c8bd50e6e2ad27d5c2930ee61de43299451042a3eac306935f1e193eae32987090dea107c3bc86c70a5e0b6c17083551f5638a468c94db26865a44847986a9f57194c16f82ab055a113438486f5083e1dcc3bc86bf0d8e14bca2882db05c20d546b29603254a12ec2b595a3033661ac7d5908e994b5aa41b745338a9614cc652587f8a1e18b2679ce291cc610bc2168cf283ff07fc0fb8244b0fb5ea44114cbd802a32f2c3dd5e32f5251c236bc50f0dad61e61718bcab0ef38a43ea8d6e816f02dc9124be197c2307c1cb8b0eb0eb47742188f00af4f0ab4229576b879e0f548d742178cca085aad2c2ad2ed51bfe37f945ea44756942d4859517f50d4e911835298231f0c8d046f98a2e1be25eec40908991d3e3a78c11072a2f725f1d7a707460e545f156b195ca5ac49db587384ba618ac38c15b0a5261a63c8986897af0e5c5eb586f904614f2ad2d5a517f961b69db859d0b6e2c22588cb110b3e2c22c35cc5f18c22fdc45c89dab0d31e643d0872282ab1c341878155034d5ea6bd49658b0c7084c97395c2914b229461b57a9aafe482aac0c0c301f13f86bd490689f5756047f08faaab030c9cac04fe1863e5a4487b4fab9f565a447f0558186365a447e35565806e3cca964d2df1def1e643d087a50e4533f634d8cfc914b08244524b01aaca568a4dfc9bf072e2682100cb4106ce282a0fcc20103f22c02748d2c91dee124c7484d57862a0c846ab4bb7ab0260a22c8c7570b212e3e5c7836506ae2eda9bcc03100b24de25c7cb8f06b6303ab3dcbe506ca30cab2dc2591329376e627836517d91a0602c86650d012a8e551835f15b528ee51d82109a3f376c68f863c982b02b46c1483183c220c25dccbb906ae305269cc095048a02b40134bbb9a720d5c1b28bbaacaf488403847258e4a4dfaaf0cbe51852273c619963d1855560606980cd25f3488497c516fab023002647c0ad191d452606a80cf24413b6e08a890c94f329e41b28a408c7336ec72b8493092218e276cced922923b6a702d1e909f640326dccf8f09f63c7251dd21122dd28865108e0514752eb66ad831b1b712a866018bad06ba29a20b1c163154155a68b9918309064642554c4911de52966ab4836514b12a8607696569347268cb3d899486c32aa455089f506c22b22ab4d65b17e13b668a195e11db14f5611d93d4a2d702bc1224a89a2d62a24523516b86ce0d8c60f4f67b0c63d9c247849122d53d9e7b3848d1ec50866a2f957f04312a261b28a88a2ab48a42fc5139a2aa44e42469568a2ab45148b5848122a93f7e7ef9164a6db2a2c2a88a9094530d5c51452ef94b64e7450652b9a5724db42a4854714cd1a069778680b0cf343ca4d539f81a603349cf5139a282121c89c58659102036ac31d1452282124c7ac46f98df2139ac30c0130835617e8f78f91092647aac2ed14b22be121c8ad55dbabb644eac2dd1252d22411ac2cc48b22955df676e81731fb15afe3ea91248dcb056c39186e50f425df4b5f5857809a1e72775c4331dd561563b88e7b0791614e0269696b0a31df42f0584f802a050ac26c22f047a06b296dc22d25b541de35d863c80db0d34036834a9d6f3adc2159076b0970f245d98728b0931c941a658478c86191c8b656f3809a5bcac1ac6cf2695603eab1831094e329c489d57b18a22130a656d693079a2fceae88cac961732ac2d58b0a95bb2b745f983a7157546eebd88c3aa23b0c7c87b5011a23a405418f90929fdf40448dd84ff1fdd46ee80891bb3069403e7f8900f09ee4052c02c3b32f76176abf9cc2f1c962f92bead119063e422a56ec3a307422b725f5cbf317da16645f557bb9d920b14bb357b19c962f9abd4c42d21155e9e5e2839d184114362868824a1f743ec18f8fe2af43421427d8fb0a2eb13e48ba5719acda0cf2ad1d5a31f0f3e1cb8c56b1ad622bea603cc072f4214d42a18a40af43292c29b8c0e980f3054521854f180d1fe65c88c1718261fe45e25799826604c44fc438386860e0c1224aed95da300c1d38abc95db0e8457657959fce41827c3c48f1f0d5e260db8578af07102c232863cacc708ccb3157818eae1632771c7a11dc555e6b53856aaac70464ab14feb904610f4a384e53a61212a26f9ce531be53f763e187069c673f74829831f21e938b67168e33091612447f553cf8c8a4f3c13b52d5aaf251c26c6cd8d0c6e4b52adfc1e12b7d1a8e351847aaea75d7c3bc8b86a79b41a49e68f329ba7)))) (q (q (ReplayFast.packedGroup 6 0x591456d50bd890a42f28dfc6ef24b11cde3678736a32f01648134fe59d9e446421891069f373f94a3a8f9a9fcb3f947b881e1232d419e3c590669f333e648df848523c150465619410b17711342b8529b8cde4a6ab1fc637251941ee214907aa1c715acb1f85708c47027404d90e28c2f188c30b86b8b17319941424ed59d165e4476a4bb997762e3c2a38bb897a75a2c5e9578b8c925e2ac48c11729a9623e56e92f5155961fe5d9841ab03b10bc2168ebaa39f2f9c1718c3a955b473c1d08aacafaf54349fe56a3ad4641a288bd117062a456a98ac0591dad3e1698a8f84af2b3f6489d84fb22ad5a9eb539240aa1f1dd43b7950eaecf2e8c631835f17ed45d62819174ae9f09bc0378026ae6b45cc8c78ee521620c4c89556498cae5d3ab1bc365181558ce24888a0ac33515c2b341058c4e0412ad7c7532b5d5706ae08ad6a5ab4b5492055c1ad062aeaa34c5ad264146ee6d691baa82358cc56253a59dee14b28fdc6f70239473eb248abaa3971e5ca08511d9596530cb1b5057a23a415a8e3c48d1f112ef61ab8365177924fe686893ea08b3f9c8229794a2fb1614a344fa3a39e2b349d28c2c9f3f3ac421990709ed33da48be4f7fa38e3dfc7d1848d1f3d471e8e391cb091e47ea8e3c4930922471aadec237046a558cb1d55a98c6618ac34597d6ab2b4dbc1584eb78cfe5bda759ceb70866109c7594ab99426410455c905aa6f74634804832721114486ade8ac8a03b426480e831f224136863fd88ab26f63684ad44e2390a6388a77fc8531dfe09444e4501fa4fe0d14bb34eff90a6388c5234c1b9dfe306a791d01f09223c8aa56cfc509223c5290ac2932959388e12c8e2293b337dc48189d88ceb623c33a413b83ea04ea749c3111d264852aa8c3ab2b89548648b89f4a70b34349c28fb0a937455c89d959509f63f62512ca25147d4e1618c904094db0b7c5365361810e3df2915c7730eda1afc32990650e4a1bdcc3f51e7a2b644ec27b91568613008418482c0a3631cbc9154fb389e63eca70cd0071c3246c427d91e699ff0e8c5be4591a66653bc2c840f584ae4d8407a4ca58712554467f44d9826e13625eac141297e62e236ac6d5231529b6a4d8a6c816f02dc2934a6d85c24e142c4933f2ea6084cae0865505560b6c1648d750eda1dcc38494510dea4b5c3038a6d06de4b642c68ae505b62f54804831d222d29b6a2883550d560db45368ca52a4157d62a38535160957069c285891aea0b2432a9451263a0b8499f87792dde1dcc297829306aa0b6c3558215295a3c346528bd4a95b6074ae0549b8d8e1c1aa15c297052a114aa02c13f23fa4e54b0c53858ca6488ea2882db241d355e63a859518dd2ebe828969122812e365c68bae801308dc00442198d6e08625d6cd5717593fbe2978feea1f70da4afa4d5581da5012272c1c909c90ee61398d54866f0ee419b4f25802652b273dc7911cf50f6631583d89973092c9c24c878c925cd2354c7a10d511a9635086a499071ddc7924c09808e32e2004c2290011127e055849e8ecf0e8c3b34b11877650aa456c54711592c2e9118c08851f0a3c5858b1094db14f4b5b9391150e43ec3668c83190e29bc2a38a6c990729ac63f981f19054b8e06c949a971b0da45c64b1f963e2d02206c40d312102de119823b016d45ae150916a856f026ca7092e3056d5c369f4821083c7078cb8658b9822214b2c5bc0d700a154960ba817b1d490476187830d023a4ba28b5c2a3089933f667e916b2a4962d62b192deb1670db4b6c470dab861c340ac8ad289b309f403184d8b16314bc96858af811a021c0134ef78f223bda5dcc53117715afe5ed8aff181e326c7ed8c62a6bf2adc9af4e0f8b62383a0b0c089050e0584b275673ad7e411a652cca5156557ce12c95f2869b0d341a587912ce562b64be80c306c162ae14b9456b1531f0c9a658a780961e72c3ed87d2481629682598a3ad2244eac50d56306155c16b8284c8b13f4df42c446d58daa401a9c3c789270d1b5619390868817102c36a84c2b13b151c29a8c68ac13517cb0447f98ff2302ac4dc4c7098a1b5420d58999b12036ac4bc7bd18455ffebff803300723ccabffcfb1006a3c720f1c1e32ffd625638f815e937f26fc4e55893822e34ca29cc1fd03ea14e28eac01723a9549e3219526870b0d141c283c8b1234b24264588f877e0c2ac46c1cd0b21622e8b98f8920b5386670c9086b1133fd418f910ab10f19bca7e50fb950e43ec9c85885845a183ac41c4231d9938467148e1119c55d267f6900b08623a92b28c7c319a21d4c11786ba9f530e5c6064b71ae9250d239acfa916e21cd450d4b719f5259445b847a78dda1e9ac40c06901dd078e0f181e51e3961b63db926cacaf1db43b98904a1f7214c4804fcdacae009a509d0fb064e0c6c7e645ff849e17fa39ac53b0aaa284a2d2c7b90e6916762ce8acd18521684616459d8b3a30e42d28ad08b3b16742db8ad4b0d747f43ce8e93028560de12f85d1287502c610892e701615fce018803b1d395eb60ff87949b33318c6cc8c5aaf4f03340698026ad630334069825d276a3df2b54d6030e1146569b788232a212b9657296a8a2f346548bc56a9b0da5ac2b2dc395165158c65e1839b157d57061b69596994b3294b458ee92cb5565ec1b856a8197032ca7053b7970e362c1b7420b846a) (ReplayFast.packedGroup 6 0x52da477c64508561a3e02d8c408d1b2f54c124619892e0fc21cfc09b245e1f9447694dd01920e7c42544e781663c4204cd20b2bc5000e29680b100060264b5d80030162427c296847f1bc6576c2e682cda8024a3204cd09f0162457a001c0b1213e457c058852d227602c40018099059a0b641f1d69120950b3606980b10a5a614c20f969b278e57a2001c003013302c4c29915c800702c4c29909f308e14b41d88761059a0ba415080031d1a367cc018f4480071d840e9803700061ae449188ef08621f9c9438ec080071d840e986190d2a1a3c3488ec10862364c69d887510de002c04b80990fd223b4001861301e61b6c6c9886b246610c46d5828d233e5fdc84e93c12ab50b360589853213e611c3b081d309ce1ae447788f110e620846c982cd04023a34aa382a11e510b3616680b1213e14b41d8914b0c3a1a9c05a92b52422084c25983e3172a11ea273c0b1213e0b3429683b10d1a1a4c273914b0c3a4ad49088213096632f467583e3172933ae259847b22a1139e349868d059a02c484f852d0762164c95a9211042612cc65e83e3172a11ec8a543e3899a1bd41f194c52e1d0f8e9b994b322990b3605882cd22b10bd638482150dea5362166c2cd01b202c484f852d26ee0bd4183cde325710bd69bb85cd2572500494695da859b02c484f852d26ee0b347b384b325710b362ea80b1213e14b49bb96bd2571080604e8e4727b64f22058c0b106b107e6100836506c6286a063d39f24360d42058c3c1213e14b41d89377059a15c42b5924102ca1c9ca2b8ceb016217542e68e1b2af210240fc8d9705e902c69bb82cd0ad61c9c67592410ae2427c1d892b501624f849f583e301a608b4a06852d213e031c25986b6818f12c48e440b18762427c3179377059a15aca2b828924821bdca00863d0cb215c429696792b8a02c420498432532031c70d42f5851a0ba2166c3b126ee2a2484082cd14aa14f42a385492d6e61f4a2b8d6914de286c159827d07f60bd4b64939c859b0b344118e61060e420429698532fb20504acc943f05120a546ee84e69cc314b4c2983b10026034c13c8e610082023c14a966314b25efc6784e6185620a24273c4531cc22962166d09f0a5a0ec4166801501a609e417484e72c7259642e688a50966386ab1ccc4724820b0431b92f689cf09e4069852d07620144b809663052a59641a542cd876252fc166953f24160484bd484eb0576515cba78d68859b09ec166963909ce13a4010962aac731734bb28708859b0ec4c3e9241059a5c04b2c4307860e14b41d8917704f258e2ac3d35d258d0c1e29683b1060d420653c90812b0d0c1e8bb83072c730c848364307a2ee09ecb1c8ddd197a0c1c384563986463fc2a07ca55210d427e36386bf07620b8484f975f0425427e84f8a6d21cb4754a07509f85c20b6c36386bf2ebe0ec4c29852d0b120ac416493e12dde486c35f86c30ee61db4ae2850f1bba427c145452d8a5a28ee53697cc8a5b14b432b97ca8a5b14b432b83b12c8a039c91b801507625ae4109877505d21c2437b8813188e58e2296c3b1267e013406c85d52422630c62384af0a5a1bb4174452da67e175406c83b124364f7432b804d249e614c317937721ca1e0ca5e84350a5a0a3451d825d3049439699f85d501b20ec490d8657009a493c872825d01225e12872d33f0baa036402683b12422630c90d93dd2cba14a415080d9076211fc9bb81d30a7a3e448f7918b222a3c0c0158e3705864392c61c6f70e1a5662c60c4c3098e10e421a93808163500405858bf85460ba2c5ec6471a75615607d97cf1dfd614e32783b10e121bdc15182ad241d5f36363937cad7308dcb5c50778eea1dbc4099076af9703640699236a2731eec39940b184260ba405882c104ba32f2063c0c7227155d63aa9574ae0729746148c6313b64c3c5fb410d938a2cdc6008bff021a28f2b66c9cf18565c0c6194d61820a19646b05425a84a2602b3fcc0f0262292aaf7c77f020a196494e559597ee0e545e84fcb9f96120c7e35553ad9a0dbaa82c0352a0a5732a3ad4e127b6212aa21c041035141ae12c8a2e9f6741ac2808fb2a0d741ac27a8faca4b749f4a499442a3f347e492d545da76a14f2a23d80f06220084a3a53b381c65f2a3a5c88f26ad15de75b981686f71b643a541bd84a6150c38a83692a690606c2a8706821b038c3678a2a813f0da43db87150a861b3c0718251077a05342f4945d289e2184432885d0ff622ac11388d90302520c04f8577021a0dec03a80770379496e2af840924b66214264530f84a201ec2ab87bb06d2511c19e4901920221943f78895276603ea8fcc4090f261e842af9552a333447c18d919885731a5415c4d3b806e34ec9e44e5badf64c3a693d67f2f35095612a8bfd04a6298a12ac25b04a9345672d8d271a2942fe7148d071ab642fc6d45141a0a23e248a048a5914a47e26fccd07091e37e2a16d1b7234e121c8d95163891a5f32638c64f18e144fe89f914122c613cc8b352b58f2650b28e2d4c32b29229645295ef23893e7695a91ee986f48a407c4bb183560984c2948a5891e12347ce453387920d145d84209914a30dc1048532988300bc6204c15827204dc138802727d23052b22c5d504254a96a8892a5051551d602f80ee9dfb10bc2108efca0f7092c06181e89d773acc83d8ebaa3c3)) (q (ReplayFast.packedGroup 6 0x201e24892571b1e5374943884b0b721ec4bf48807293d2156325803d04ee207c439890909221f9c40b92611b4e321ca6e8855250d359e16f8e749ab70a8c6b74cd78dea5312421c843054654ec15782ad1c52018c6958cc31ab601640b882df1b0a191c24897f7083e10947468d6690870b7c71482a32a764fe41578cd7055a0e4c33c926910860b146d95269ae2e12441928d4c9087192cae6881b11da207c3f3881724c20f3c0318f89250e49a467b8d4d00b204a44215269a4d2363ca6e96350d9e1d0c3d885b90dc64b0c97050bf9c525c5c85f53f9817208dc151953aa7df0e4cb5c8aaea7ab145c70a53b78f7e582a9d3c4bf095d4e2677b94d8a4eb07847874135a4ea04d29a5c51726954d762bf81a0a6975cbc0109746a69319941414011817601d400853479ef2077c8b9533d849a54ba459c8b30ab520ae1b9882aa6370874465880527f137066e08fb1005a3ad2179c6cf05e5363633184270d050866b0e9237002a005c6c64207815e4b2423c4141822a48ec0a095c3040e0864964870c9cf739ec8f8d1dd090646d4a7b91f08abb17d40ba855ca3e3477424391f0a5db1734b2c4cb3884232ca952c42f02e60422454c8a927fd472e9f780da9cf7472c7ca4c09803639ea31dc7a10c750f6631b83d88d4308dc60446698c5e4f520f8c64903e110363508668803f007c2064cd5846e3352004c23500112a9e11b8aa68dc31b1c37046758f4219d26cfc0451b3d02c61aa80b09cb70f7c72d5293845256f277fceff1c4717d47114c9583f608dc64a500f84b657ca1bad593276d0cde1ba8336995b4a046564f398a5e5c2a702c4911c0934e61388d389b7312446dc4f258cae3ce273dc01f1e4918ee3d28e7a87b318ec1ec440d802610327f7cfef201d49de79496911eb11e361dd87af0e2e1e32932c62f04ba5c3265cc0e3018606d465c521b809a48b2083c689020d410e124824b049a260247fd35d0bf51b8653686e117ca30c447f8acd0d56410c5a248ff97ca4ddc29683b1185e273c71391732d0613f461446e1a4ca16241c98be518621efc3558d6526ee000c617825b139e0b845a2825d0d9e1b849a5934911fe14bc2c980e30fde486c07e80730359499636183f0a33f1b0494e87228a5314a429386730831370601780391d4935fe6fa8c4f0f822fc2662c259274e615263dcc7b2116190c8344c7b8c8a192c8da4ba997521efc3da8c7a97532ffc3d88c0286bf2ffc63c835f17511fde01983e710ea1fdc69d800f0269169e02c80310c8e364c218866510d649dc9c497f7233e48cc36d82511c6a556a0f8c48b013a55c40f88693091654142d3978a923b0aac66242218866544c976950682f3016c0178c4104ee2474110817904a2205c3db8d7f2e410a160bd8c4080ff00bcab3881911c6191433284310faa370403f854f193901fe3328059005e559c40b9233050a2064471881f0fbe19142188dc100fe4d1c64e87b72fdd495602d95152995472e24591dc9d8b26cca7a805f00c2361a287c50f254939f611b9265008e081484f97a29cd3066c69fc571027e33a69bb8706954348949d247a990d621d491987e130591e7eb3c83888ec73b142944241847a1e94731853d14aa10e4295423785b21e7cbeb879f04821d8c16e82368ec7065c8ea952a846f536c73196491c5235bc32583c110fe018c11b8cf330ee13f42798d3f02ce32746778cd3040a623a120c79f2c9238a46b795471032238c32582410ec606643d48e632c9238a4031931b1cde544c6f647a9855e1d8e12081670f3e59247148d6f0c96018c13e82b105ba0b84327868b18e219b48e585231c225a4464e929284831e7cb248e291ade551c40f887300c609f43d482412f461d8c102879515420ac4291926508fe367470884c72ae52a86023942e8ec71e7cb2487631c520b84734848d1ce91d8e3cf96491c5235bcaa3881f10e6018c13e8d9d0ec60ac47468e108ec71e7cb2482af1c5235bcaa3881f10e636741e0804705ba0b8404991d52396382c03292e32bd62a8492a87631cd11e7e3cf84a529ee1c1c16e91ca8f3f107c0318e291ade61dc325879f29b6398c27e84f31a7e059c0488c9d19d262446774d3f808e337ca5f8e7c8f3f1e7c02381171a7e0244bd196129a7f4f9c37a806304fa08bc1589689267a614cb20479f85c2107c7148d6f2d22192c031827d2d2e0ac43cf8167193a338a3cfc47f1c521e7cbd1938d24ca34fc001933d0c6e4a348b18e74ad2f024420f97a31c5235bcb48847f271a5076001870686031d1c180941cacf30efc11482350386629ab2bc2890e49591632c9450ac73194cb2b55e98c5e5ac2a71c25d0c5e375c8f298af25b152ee15781aaa96f097431783ab2f824c440699220a94f1254c6046b589161ad404e94e2a81b18bc2f69696a4ab0abc92a413b822604ea98ad315215507360e684eca7b700d416a53d583964ba29e4d15f30b23d7233ac791068a19d29e3ca6d26f94f060868be4a73f1efc1db835f0e2e529cc0b437b8c8219ec1bd4fab91722662557cfab07420e5455751c981720acc1745151b0d214928a6c22d047606a284fc1950312619284ec6572b613d1608284189dc74f5477183509d8359849b74e8d8cda3986327868a9b570164c1c4d9f80ca10e404946558caa52ea0bcc645082a10ac0bc4ceb86e2) (q (ReplayFast.packedGroup 6 0x26aa6ffc2951c12024a6fcd15520d537b608294fc80c7018c8cf418b80c6062a6f0c0632819377e0318f109bb3018cb1c4dcd80c63b126e5c063213d14e6031853889cf018c2734c8f80c6323a6b0c0631ac1060603181809b8f018c83b4dbd80c645426d9c063288d14ce03185329b63018cc3f438380c60e0a60ac063182936a603196a89b4f018cc2b4d9380c64bf26c3c063314d361603198a0870b018c1c24cfd80c633f26c1c0632f591b5e03186d68df3018c37c41ff80c607fa6bec06330e135be031986a9ad7018c76d4d6780c6361a69cc0631a71358e0318f248dcb018c3724d5f80c6612a6aec063301d1a8e03186a29ab7018cab14d5980c6580a352c0630d491c8e03187229a9b018c7014c8380c6320a6a4c0631d3134f60318d829a6f018c6ae4d3180c6385a695c0631af901ae031806a812b018c04a4bb380c62eca57cc06315f1063e031818e921b018c486490580c62412440c0631101204e03188128f57018c3d5479d80c61e7244fc063113d1bee03186fa8d77018c35d467180c619c22f8c0630be117b603185ec8793018c1e4424580c6091268cc4332a8132ae892912f208e3b5c2f7912c992f10d4254428f851e38fc6558db1192d332678f8e571b6e33246dd4d15862e0c947e844e58042500438484e508f90de6324837894571b34515411d823a4c72685c01524bd341e020923a9a0708b4b67490184ae1b340728901302d33e6a92962e99ef066c565413d80c601042f68191027933ce529867f20cd085e322821699df092c12689c499d7018c12e8d5899c7074c096979914b933863b08cea999f04046674cd38c5e5752667c1d325951fde24781e10fed332e20f983e9987196414f82d7227645cca288315220d32feab496a3251e0c9c65f91b7234e3fb4243960d236532fe240960d2002120c8064481a2c6477c24091f2997748ecc399598996f1fac07d4b9f80c6516a5c6c651246d2896a65816b0a864af246dc0632c7231c242ac321062a0c8c7d347a5810a06921e0c3b7077a2ce21dfcfdd0c1909060268047096508be8bb919b01424172079d3df0899018e031827d04820efc1e082b101e608bca6443c1845e20f407943bf853e35bc1df8cb701e608bcb2494c9197e0c7c66543bf996e03cc32b822f2b625d749278015077e0f0425092cd0e5b0ba4a0082c0878303cc32b822f2b625d743d28415103e1f9c017964910aa33e46a483c11a7a1cb4bc38d4d05be34da42ac0f30cae08bcad8975d0f4a105440f87e70c8a11fc01783bf063e376468181e129c254146d386ed1b950f0620a881f0fce00bc1e047a5848239ba396c72d19f11e5e8f094772a9a27fa120c2ad04811cb66a481f11a790f0623f83bf0dda1cb46d94241878209046f643c1845e5bcc0794241999e03cc117883d1add08f65c68a2514dd08be120822f053e0ab40318059083e39bcc1c8d6e845f0904039822f01e608f43d283c1086e11042958e63309a14f2142c64905090f06120807300c609f415882d71bda382c65b83151b99090667180f3088608bc0488240845f21543cb80f3045e183c2208443269a0f04786822f0f2e03cc031827d077e0f0415880e726ea4fec1ac8aab1bc121563cb80f3045e183c220844300c609f442a82d7056121561e08797045e3c343074843a0865994a9047a389e21e8a10cc4950431201e38b85a485fb0e6c4dc4237810a022c01340f381e639bc40382ab10aa08dc46d884305fa38a46618cbf05be33dc2488f890a064b346774855900e210c17e82ab10aa0b7c67b48559086236c40382ab198608dc0798e290142107c7348cf2846f201c46d88432a7608dc1558cba900f37b446d8b9f10aa38a44038d6f006e018cab3881911c639747318199199f32dc18b83251a61332634a978a975b190ca0a4b9f87820d6246dc2d705f9210e17e82d7100e38a40798d6305fa39bc039885500c610c402c83c105be210c6c2849111b65fda421c431014239d2189c4311b550bf617e83130b1237b2189c31306aa32dc5d6884290ab03cc6e348439abe0c5c6de431385b60bf60798e6f108603cc714806304fa0bf41588e2901e6210c17e880701720efc17486ed1a2a190c03183c10626536c679836f2d22059c9bc8cc28627190c18984311b265a4443a8d5f1a5635ac3f4809d11f90c4e6618cd3197e215467042fd996e0a7c16c82fd1a16340c18a8d0685fb0b0c16c8643173e332418982fd199d0c4e031831319a60c546654cc980c633dc1898dfe973f5c5c2488e1f062a377a421c2a11c1638a440383bf01720ba437688431a2a12b49f7485583be5412421ce0b05560efcae28bac900f346411b953a85fb124401b80631b260c4c437829f1bc20e7c6d440f39ab64fe468c82af19c60ab40798e7500e64fe47148a6d114e490c3368e1100c6192c1e09691193a11fc5cf975f1bf103ce71480f30142107c2129571103623b41df86ed0c9e1a2c638866d0ec2391c71e40f38d5609d407993f905d103ce7148d5b0c9600f442182ad05460abc13b881b11da207c43987e7102e49846b38e1d024a4fe433c82c51a321244484885501e6332494382fd0496201a079ce290c9600f413b881f10e6242440d88ed0fce205c93086ab062e36a485f80f3100d2156248864b007a09dc40f87e71b4e2154943824b05f9) (ReplayFast.packedGroup 6 0x179c2f485e5190a5d5465143f78cae039c9668219a8a22ae207fcd431a36179c2f2852f01fe39ac1fb8ce52e56397c10c94d11a9e394473b93730baa4ddc2458c6c87ef195c2f585e70bd2179402283f7247e21142e585d5190a328c6a793f281ff074c6a18d1b0b26084c3e68ce5296a39c407f8a75117e35c473782e5092639da53ac32511130aac6f740ff8f92540c07f8e428f9b14bc2c98d2f1a8613fc2f2807302e657b453a43db9a361f34715933f2c9235b423f8437086a33947388e6507b639ac4448d711166074c7379711118922ce2f485e5116522267359649086a39942f485e5111222ce90d8e75027e397c44d816709e222ca444d649086a34bc29697432eca4c2a1edc02b267e11fc02686572b6a0f6c73b8e5108b2223444487e90fa22d8c73a47cd9c86179c2f28e2b267e11fc3e68e712a0621f443d87d11186221cb948e51092a39ac73a81d30b8239ee3b087069ceb01342f385e9243648ec0a18e5f1b9e0404b8d47cda67e11fc02685e70f9a52d47328ce51c4a21f443d87d11186221cb948e51092a39ac73781d3243648ec72f8dcf09e25512737c5e70bca16fc2e084f10ec2398e6a78e5e9b4326dc7128da09c7f540c7128cf48ddf1bbc08791a89c7b10b432183e89c53221c22c40db81b6061c0c988809c4b17ac2f4971e992b018402f8c94814702ac05480a29c2f1a4c3114e03858636d26fec4292e6638e24dbc5eb0bd226da5b5c09d0bd6179c244972316d52d8e0e994f8968f2d8c5a34daf88fe125cb948e50814736bc0518e249b43364414e8cd899a7108c2128b6d9ce20abc6724b6b8bce1794244972696d321c40f0974496cf0aac6724883890a5ca44418e8096cb346c735848f1c552d8e92e950296732ce46724b5b8846540a5a9c037168f191caac4b398bd617a402d842508012ca6241845889cf02bc273445d8bd61174b9e888c963329b415e82e895a733540698cd2953339ec8fa4a2b8a7e4c12508d75d195d26ae94795e0929b52dc569494b853e0ba247bc2db05611f3e009801b26c11d9615684508ea3605cb0782988dbf097431793111ef9174e12b96da8b8f375c0e094e28b5f3fa42138ff48aaf18bc09c818519d514fe317808b010a33aa271c25d0c5e57a406680d3012a07cc7be43fd8f9e0ff42168efc87fb0ff421484271de90ff677591a2878329b4363989e85fb0bf44ca437f82b60974675944325450dee048845083d72ce45b483fd16d626ac53681eb06f628441bf8b6707822d6c27188b905c614fc29d859316a62d8c2d7942116da0ec49ee453f87fa0f045ad81eb01b226ac5b4837f16ce0dec5088a6d16722dac31788b905c614ec2c98b63096612bca1083ed08ca3bda1e0c9ab16d20dfc5b381eb06f6284412e8b3907fa2dac0488365302e240445c82e310c22d4c2978593107e03643a8943b2bda2c6459481252cb6187a1bfc1eb26ee2db45b4837b1422174c5a986b307fa159459c8b6b2ef62d943a0876686f72ce45b483fd16d626ac0b3836906fe2d9c2ab81eb13562da459c816716d60da41bf8b6707fa21142af83c083d72ce45b489ab0a7e07ac0b3837b16ce0dfec2088b886f72a6429f81eb06fe2db45b48b391356605c43083fd04ae2dac1bd86790b8e155e5a989010aad171e1fe8b6b1c3a5e94297855f1b422d8a1bfcb69167226acc0b885f11be095c5b587b707fa4e6c2dd8b6716a60dfc9d6855796b647e41e0c1bd16c50dfe4d585bb16a64e6c5b385c3227a2d921bdcb69167226acc0b8861120e2dac3db83fd27525bf45ad91f916c507ae5088b69167226ac29f981710c623cc42f88df10ba213c43288d115320ff453683c116d61edc4a5894d03d60db458c87170742155c5b698a916ce17949a0979f26b2164c5b285c7165206d417c837f0f1225c41bd968c8b8f0eb43aa92090efd155e59c8b6907fa26ac9cd85bb16ce2d4c89e96e50b862d920f5cb391356605c43288091532155c2e38b6d273616ec1d28b6716a637f4b7285c3024a164c0f58b648b8f02441d685c716ce15949398dfd25a221fc97a45c79356605c432889511a222e49a0979f0a5e164c2d88b6525a21e145a98da50dbd155e0488b391356605c432889511a22a6459496af0b8e2db42ab8b6711724d04bcf8fdb0a5e164c5b28b5325a236949a786dfa7262d6a2abcdfd0aae4c1a2e3d39b16ce37f4b728557824a164c135453f9672138e1b28b6a87fb2dac4d58b4709c62d6c07283fd142228ac5b443fd87fa2dac5a38b670aa238a21fec4e3168e2dac59c8b5b13562da4701867f07fa0d549788b6300e6368a271cb4716d626ac70b852f0aae154429f8a1116ce2d8c1308b690f6e19fc59c860909c65f842c9879116da4b7c2668e3d16a61acc2dd86df153223dc2e388df16ca1d043b24e3d8ba2136c54c8b651baa537cac14e299672387e1b2968a9c2f2da459c89ab168e2dac1b285769c1729d40968afa9887009c2708a2c944f0d8c1ab8a2683db1ec40f646238c924dac13b40c9a406188c6218277102e207c91987e70192382caad8e171f89310e30a86452072420c7dd90911886426270ec5cf0d8e1f0c32b86070e12204c95a91a126ee0b5c38486f7042a387490a836e9c3b1c2437b813f127d385e86581e11e85384620a902c9c173abc93a8e9a9c072ce45b48b5b0ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa214ec3f7053a0fdc21685e90bca397c279947f10e222d415585590e5e37ba1fbcce5085a190c07f85e90bca00c41fb83e910d621c444c88b50ab6059c1ff82d901fe179c2f48d770803135c08082e687ff190c01883e92e2221d21fbc4f31cbd0f9627e8cdf1cfd0ebe6ec8a73114d001605280a71bbd0006002800101fe38ac72f83af0c52194c32786591cee39c46b8842316b621ec3e4888710d62ca46ce8e51091a540473543af80021e0c72f429d854235c2002c005001b195cad880fe800b03fc0248657083e00342228e71000a540a006c0ff0092195c6728e25000b53c491f91ff10f639dc23f8e291ca100060028e6501fe000402494bd27720a74672841f110a21e47124001800238aa002c00509e213d46a1800d0dde1212002c0011c56001444e8887053b03fca7b8e6b0cae17aca7891ff053a39da006c89d110e226c43c800101fe17ac00684a529ee195c73b8e6b23fe0a76adb8e50801b26dc6c8800d2a06368471c400d8852109c66c829d1c71001600085eb0bce17a4b9284d709aa0034080861b080e21f445a8005083e350cb2483f6800b17a42f2855b02ce03fc1738d42800317ac2f385e907ca13cc210800109ae135400283ae800317ac2f4889b0fa221e443883ff0802184400043e587ca13dc27d8497081e1bba24bcd43090b03fc6e7960d1cd50f96242886b0f920f92242c5e70bd2103cb9284d709aa001408086150dce0fa421184251cca12149fe8cf4890b35cc6a1440f913621e41f2cb5b16720abc73843af801a1854be9840085a734ac09c92c8859f494c377412399d247f208fd5c50dee48ec65d83af0e0d043ec61923a81ff346c07f82cf1cee124408f8d43021e373c08a86f72c8a35c49fe8e712d2210b42188e651ae63392087cd1b059e39dc09180ff0c8e17ac1698101021e397c37a96151ca2492c207876126150b4e09192cd1c1a0b4c18d8d7085a7346c1678e7702464b3470680ff0922191c01b85e70bd2196438486e70dea397c26e889d073e380a167d4d30245090e2178b6c824703fc1ef85e70bd22d940918e7704860b3c706877b05ca0b4c6b88e5f198221ac44c84d50dce550a167c243024639dc73580ff07be2d9468d80370bce17940f285bf118a230c3f488711ba233046da82cf1ae10b4e37a92ce8487048c73b8e6b01fe13dc72f86f5259e38347358d1b03ca03fc27b8e5f09fa399408f8d430dea531472181231cee0f7c5b28cd304860b6c6b8424381fe346c2f585e90c96367469d886b00165cb2091ce6b01fe047c6a1812309fa13dc7328e5f0dea5314721848527fa39c2091c0ff07be39ac5b28d1b0bce17944848871118639ec2de411f9a3603fc01b85e70bca090c73b8491023e39ac2818b692a59047e07f82431cee191c0918e5f0dea346c2f585e707ca39c42428e43023e3994280842d11063944b0a82d30afe4ab42048c38823f090c73b83e51ce2121472181231cbe346c07f84910c8e1bd41ef85e90bca4f5428b811f05a6160472884ad29fe31a420f86010c063532242cd1b01fe00dc2118b4687cb048c72f8d1b01fe090c73b84910c8e1bd401b864f29de1d843b787750efa1aec3178e0d0c7a077ca3a82011b6a1a9c72842438246397c37a8d53048639c432981231cbe346c07f803707be179c2f28b651cd6140c0f085bf118621c41f2841f1bb253ba121c1231cbe03fc1ef8d1b0bce179432194d116ca39ac28181e12d663932091cd1b01fe13ecb9287d110e2242473b865304861de4091848509363942091c12319821226738845d854635c2121c0ff09f65c9444e88c107be346c2f385e516ca5c9c73540ff9a3603fc20f8e2b2c92195c12184891a8639c4a64883d249e339422e8d71002e10ac7328e4327aa397c24b8e6b299a12542078e76892f13e40f0847f0bce17945b585bf1ca2231424b88212ae239da244ce2b0cae5e3407f445d99ca10cc73842439c5603fc20f8d1b08ba52d424486571cee33942f585e9052e1a2c6cd865d0cda0a8c02c8e431ae2090c20344898cae186222ec0ff083e117446d8e7688bb38ac07f841f1a3620f4207ce5108ba35c2205cdb10a360f221fbc4271bf90f6e5c38dbc81ff0f6c68d8e2b1a8603fc1fb8e6b03c2102cbae8d1b1cd6078420585eb0bce17a4207848915e62bc42af97768913346c73581e10bd247e4571849314da39da207c1e10cae17ac2f485e515ce2bd44a08b050912124c7288e770d363bdca1089ff02622bea205c6570bd6179c2f485e508160fbc2508af512822c245828463081e507a250ce6b0cae17ac2f48e1d29de397c27c8aef23f22bda205c5eb0bce17945678ad709b62b521fbc3f708fe12542508e511cee5ca444688210ba2350c2f585e50b82102c57a813318fd102e24a86570816102426197550c5e1bd4288440b892a355420583ef0cae350c2f385e90bca322c6518b0512ee623409786f514fa1444a5345c18bce17a42e185c123f23224b6a8b031cbe04bc27a8a7b0aca39922e0c5eb0bce2bcc0998c7c81ff074c68d8d4301fe3994a5e8ce50b9639ac2e080e72eba5da46b884411c8639c4b898e3e8b8352f4672847f0b8222fc46287c924d620847128daf1c8639dc21a85d1907a55c46b845c18bce17942e085bf0ec213e473145cb87ee5cec24a85cb0baa10d46a785d10bd6) (ReplayFast.packedGroup 6 0x16f40568fa31d8e0de4ac745bd8a5e107c5728baf2ad64c3455e8bc1180252945fb44f98efa1bdc1d683110232571424f8777045a183427c85bd053a0d1cb6c80912c3116f611687a12d9e0d4227cc7770efa08b430686f7075a0c4408c801d0042514c24f84f90f420d440778297052a1304c5d44f98eee1df4116860d093e484c14e44f5a1a2188a252cd3d1a6e014224fc3ad29c9117628d8d5e85cf514c16e877d096509ce827916722d23d840f8914e82bb280c1b289f4804f0ec401340ada11a457c192900c80cf1bdc139921d1a0a195c288402780ce000c013920b172a57140ae878f0ede13d40569843093d06fe297986e815b009c0ae876f0f1e13d43cd806728a2195c32c920b172a4ddcae280b91b120364056415d80ce514432b8659004e1bdc188802124162e54ae2862926ee057495a82131b1202e406c847b015b0d5490595c5098e4dec65f8b0b25722f4c05684a482bb019ca28864f0cae196401382ab0dee0c341a2831102ba00849058b952b8a18a49bb8775079206fc6b393d8837f007401080ef098232bc79c95791c31019e37b8027061a0c440ae81bf2b8a09742658d0304ba4ddc1b6845d28ae32c40d44027a7c2070c033802706da21fc27c4027a7c20b9c15d802685cf019ca28836f0606195c31486f725e62e541aa93770ad614f49f082c70576162c15982e70baa4d14258458b88fe11ec7bd4581959615669598dd2804f1564013455b8a5e5adc52a4559a8a2019c976937706aa4f8432b82c709660acc48a82e7a572156c4e28bfd17fe257c59b895d0b01009e033945106de0d0c181829306aa4f8415981c30eaa195c9bb8273104651c42978571081210440138f8b0ab20b9c0ff8d97304e5dac694855b138a2ff45ff8b370b03300438d95e68ab75a2c5aa89df289e31ca2acd3e100ce514415586590cae0b1c02840ada2ea3f8a033c1c327c2514432c864f00061bdc139825d09f204543868139015a0ee42f68067056113e61638dd689eb55d4ae2821289af48a4b7c44d5ae92563c1939698894b32fcc458bd3180257445fa89c5166e2ff40748cc48943194c3bd852d0b12488a24dd451241d125e31786f1020a18b2244c013003600746f08ddc890b5a140b78363144e14c45144461814634f222ec62f176e000a22cc20515710006000878c881f00049cf433780020cda203c00127c51006000926e87ff0004b7843f780024cda113c001044d0f9600087d68657000440642cf80022372152c00111b10a763bb877107910a165f48bec841b0b6490841fb84ba08346918235145507ce02c87a881ff0184a2040a38096028c0a18021245a34fc0cc8e692c925914116823505460b0c14683891ade09b432c8707280203fc6b084c1097e2a8465784ad135503fe3ba84b3122a2abcb9a40a39a7e09b432c804b026e484496487070eea36a2034c70726ee15c2029c13f26ee46042b5400fac2653f2004c18703261a82000c0091cca0004007800d88763a32000c0011c8607cc0348009001a39946b88e711bde03fc715843100a6028c72f84f707fd028e0048e6519ae028a029ce7103e6002473280ff1c5601a46b8800d1bde014c72f851719ae13ac49f405380a6350c18b8484801b07ec0068e2b01ff03fc0248243886a4ee20fdc1f300d200247328d711ce207ec6a180531cbe145c275831f1b9d07ee0f98e71086201a46b880091cca0f7c07f8e692bbe335c1ff8cdf1cbe13dc73541f396ce37bc67280091cca01a40008e431ae210f4032973701470c946a1406985b203fa029c4fb25ca0fe2006ce65001301a4738845d00a63394004800d0a0210bc0b9840e80d30024034817319ca014e00482af00a635c473882a500d205d46f7406980120034280803b0bd21794216958d1c79014e1578009001a1404738842d081e05d4444400d8002390c715800901fe17a42f294f70cae012473584ff001a107c21c8ce502e6156c458923729e247fc935847f1cee116472840099a86002405180531c5603fc068933e80a703fc0fd813f01fe07ec114800f008e064413081930c5e0a740298027022e38acb24832b00d1014e07f82d900a638ac252964919ca39dc6b88def083e0a12051c009001e14bc07f82430c5e028c16781f3012a4ed2167c009053a38acb248e6b083e22ca14ec0ff29ee38aa051c0ff014a02ac05384cb113e21fc9f3829d29ee028c71782cf1b850a762f385e90bca162c3048ca28487003c07f80470a5e090cb208e2b29ee195cb2491ff0c125d0c317879527ed090e00780ff008e07cc10294bf1c5603fc32b964923fe0efc034c58b2e85003e0008e42801300246a180ff022e01a400781fb240901a607f862f022e011c00080a5004e01a4721400f81fe003c11986a0801f03fc37a92f70c5e011c122889f2f464892004cd4307ee10bc20383e528fe21ac44c926b053a193c121816701fe011c00085eb0bce17a43178e5f1c86135c26a86ef0cda003c08086210dce373c00497ab08c218f4ae2875d1ca10f96121816701fe13cc1f2429d84860fdc2178167080e0a7407f85e70bd23a0c279947f10d6226420043f7853a2db2121c29d04860fda211cc9528810fde203803d07ee397a207c5e90bca5634a3f43f78bd2179427983f70ab5101e14e848887ef179c2f488b1116a226443884d50c2a)) (q (ReplayFast.packedGroup 6 0x1bd470e96aa89e362b467d4045808a29b4a64411f8b96047a242c4f10bc501e632b8782808b532421c8443296a0114150809105560a5491f88dd121201e48309133062e440203cd18b083e121483190472042416481e86412a260cd403c4485890a42ac18b90a0890b462c20f862f297e516465e813f287e34cc422931927b603642428f5692130fb4a28446588ca5ec246ec3ed0e121bdc0254319991e0ba2025cfe31faa0c9418c903c8087010c02581aa8fd71b3c0718a2f0fd60bc246cc1ab0c5e5f9c01f8d408e171bdc033870a8a0b1bd428248d7888253b4730866d0cd64ccc70e969c80a7014c38348c5ac5e33e4bbe47398eda1ce2046c42d2a26504c71e4087810e02340e548c394da400c2c448c1816204fa45fc13f1fb21a863508a50916704fc3758fd89163403c7748ac491575b048ac489d8e365be244dc7910f321e84a2f890c911b1ae4388c7110e7e1ebc15292469113261453b8a41275229aa0fec1f503fa0912443c4632eb1221601e97f2807700ec01c938e91070d641b78fd890fb577443dc13f1fc521e612b8d26901b192492546ff83c215a2185c30b0dfe0c3a3fac0a531311f5e3e187790c0d1f460178f08826b1f9c3fa81e1092604d23e6c0590f951ea607180fd263e4f4a3c6cf1d1fda12448064785895a4a3c2b4475dad7a3d74869915f2276026cc5e47458c92541239cc77307911ca62b187288e1b18bc31386312cad1bbe14e93328dd300dc018803d1d111a86098813313ed1a6e2a894848cbb0d9c602461b829a572a24bc49727b918663b787750791185658f8a0729e516ae2d58a5c849309241b395d68c233dbc63145698c2215a45718aeb157a1854573853b1f562ba230ac611157a2bac3dd861513f2266412b83cd10c2241c2b48ae315d23dac566927301222a9430c853515c118662b48ae30c222bac3dd861513f2266412b83cd10c2241c5748f6b159a159445587150e724e5c33c83fb08a11856575856915c643ec57046118c2a2af22b4cabd0c2a2bac3088acd0ad22b9c9e58abc8ad32af4575856913f21844566930f1331184657589990c322b9c55e861113f20da42aa88b915d1186655e8611122e2bac3dd89f906d20f3443188f310ca22544cc91f915be03942858935126e2ba430c86cd2dfe4dc49d482990ba61a4c33d867d07f6532c04e95bb10f621e4552888711ae1d14207461993322ba43df896f15bd18561b28aea8c232bac55e83650f76266412b83cd10ca23442b48ae7291e52122b4c3650ad2368c0398ae91332184430a8ade8ad32ba44cc83550ad218568fc8acd0aee152c570456993322ba41aa981710ca22543f782610ac2095c0ad8adf01ca0a6430893a90ad20fec0398acd293a5f2490d81a68c230394c0a8aea8bdb3664c4e8c6b0a6231d2252c051094a04fa2f5c7c3274517a63ca94408bcf179c97d8eef0a023c2a2f3cea11d5213cc75345e594da0ba22e8c58d028a4ccc3ab45cba67e013437b923b0baa1ba22e0c19900be01846c14587aa1e161a2dfcc372bcd16f69578c768b3b02940048cbc8b1760747cf45339e5a3c6418f8f4a89f3132411d852a89eb3f2c7e940db808e036cc33442399aa108ca7a44eb891a4222265c02f299d127e2a68c40869315b48d08566868b1204a1642e7808e0a1c0b2924111020ee2139c261099508c6b2c92c08233019c00a801b0042323c33495aa821b04b41d08fe28193008418182c0815b3fcc7fb84931e31019ea2986f7075a0c4408c80ad061a019c06487a104620d44155810c84630a54086d3fd08a5032616b82dd0dee0eb41888021015a0c3490588230efa5184ae280670eee1dec3b8853328024d14258890f1a8e4a0c70d827280cf127c37b94e70efa0324a2884eb028a196432b864f0c52019c14e834706920d1405687770ef61dc41d883ad2b8a0c44010801d1b620b7408681a904c208248ac858b04620b9c6d691b91fdd0b9e8e09691212508c66f983251ff504368ea82b080cf1deca2982dd0f42032405686f729ce1df43bb877128a2193c2758145075a0c4400b8021003a019c6d884b1121e57846ff83fc81931c9c14e80ad1ad2208c905877d0dee0484276878509761dc43bb8d310036587c3bd87090cae4d4a056c49f015a0db43bb83ad0ee202b429986cb0efa51843bd86f706220b9c010849f068a1a8cae4835528a60b7448a82c505ae007490595c5004e0ccc29783930ec20ab415584f5019232bca3896cd1c25032684d89151a6212d4b8182312136480c8478277103623b440b926b108624547639749021a58d4a9197b51f1a0324b4044f585ae1deca2980ad055a426c1558777075a1dc429986f72b921df416e891506220b9c08c801d24165714013849f066603cc27a82631ab6130474944f5883e157c1188a5d18c62fdc1bcc1bd18b508c6901908f2d2209dc40b9233046246d4aad90b884633bccbe28eee815b1deca29877d05ba245416282d70dee0eb418882e70042518490595c5093e0e4c3b080ad06f201cc8ea841f1fd6386ca0093a124ee11ec8478fdf046213d21bcc77b05ba514c1d695c524160b9c16b877d122a02b4013837928c25f5c70d969b0b3a2eba1bcc41f1c36526a056c4f90ef6514c3be82dd122a0b1416b86f7075a0b9ca3095c5004e539c3bb8393234234dc90193fd0ec2) (q (ReplayFast.packedGroup 6 0x29a43598569147a3754432880910c220fc1d297070dba0ecc52e8ce3289a0cb4530870d85ee5eea36ec33d14d21acc2b48a3d074a2422359ca3d1306074c3598a65067a29a43d88257141a038c1d194a110ca1fbc44a86dd14b64bbc93c93568dbb299c3598a4f067a29a48fc8a5f250659a2359ca3d1306095c532833d14d2283435983a31a4d1ace532867f14cd129ec0b88650fde22f403983c305ae44920f6ce1b0ad204fc0f6433d947a0cf4001898314ca15a41d0936710c623cc42e92a910ca1fbc3df8a0d0d9e240ca4f88bd04fa19e403982b105ae242219ec36f1306299c51e8a6506aa0cf49bb8569276e21749548861107e0e8452e8ce32c7a0cb452f82f72bc61dac506433d947a0d54531928110c623cc43287ef11a2299437e8983141a22f4bcd843306790fd61d08568867b1b3c51e8a67067a0ccc1fa8970867b1b3c0718a3d04ae0edc53387bb125224ac86c8a23302e513c19e85d3081e219442e809b0d2e00ac954890304fe02043e587d9029e57ec11343f58d9e038c3dd872f0cf6605c19e85d310ba00ac954890300b2129ca2441ed99c63f62052c21311b9024e35981ec800b5c7415782e1000a024cb3580a9055609d484d915322da450c86a91f12a8e15a440b881b24c223b416e8e4f2265024e1fa82ab22b90016386841f0dba19e401f966b2a16024c05280a7000a062c455470d8dba0b8438647438dae1f52386c2ab2bb6628a36ec03f247d1b5e8ac85011fb1193619283211fc50236321808c8c732fc41d08ada8c230c6c88345eda35e5a44842435797360d5c5f342bd81c60af2203c71b26810af6b7396f90cf20af446443c381c6095c3df94a11a4e217433c82bda5525fe415841efa8fa0d8c1b28a8c838702c4383401986aa011c13c82890cf20a5c00c8139016255ec1ac8e1b210207e4a2b82bd03de0eac0e1940b0c9a0ba4159926d30da5b8a0f7c6cf077a42041e181ef06ce309c5e486b30b6a1d0c36e43c384ae349c1b18a38857b51f41b18a8d2c7a29fa0f7ca31149a292c52187430f5e1acc38a840680330064144829706aa04fc0f7937f262e1c84ae141ef851219e40928b8f28aa0f2c15e839303de0d7e5de835e83df038c43c8f1b22de092c2db80c325d607ba15ec2790032011c00a82bd171229b4396401980320eb43834341883e447200cc28906aa01340238279003204fc1a083c30592506a1e1c2e90bca0f0c539950d0e1a04721bbc2b306ed0d0600c8289052e0d54023827906824dfc3c887a1173d0f0e17485e5114d0d0633c945507960d0415982e90bca229c539950d02390d061a083c304963c6a1e5c3cb06ca522a1e5cb1706b62d021e1c0e306823c6c061835f196e4b1a1afcb9306b6308a1a0c3c324da2ef200cc289052e0d540238279003215a409f88c119de0af4b3d85e516321a24159872522de0d7ca2a87bf258e4aa442e83a107950af6144841f2fad0a261aa8041009a09e400982b113ee0a2431c82bd068249cc6d18ccb2cf50d0631c8e1a857b18e470d86390c2227dc1aa804104f20ac413e804d008e005c09c81592ad6403c46085ed1116214c2c985e10ef20ba41a082b3057a5eec1a3877524fe1b5c36582ef1072234447f967b159614bc2fc48ffaf760d1c020804d28424d0c9cc48538bda04e431c861106aa010413c82b1009a214c53683413056158c229434182722abc1a04853acf632bcb4c8acb3026524c55745ed8c722304ab581390c2227dc1aa8041009a176457285ed1e0a59ea2f6c13915ca1764807804104f20ac4144827d009a011c0098a6d0bca0acc0d0870729664f7442992b50eaa62d4b0d84c7079217b406e87ad11fe0bb2460cb5906ca2cda429c04704f20054396463993ee184430a870704f201340238639279a0c84a0d463986aa0064915461591821c1a308c707058a0b7c1c989f706aa0104026804704f2004c3b083ad076204fc1a092731b4647143088cc92cf518461c981250c2218e465796250c2a09341e58865101207bc99380c3137518e63088393259a18e455d8639177e2cd465c89c28c23164c31c8611157616dc5f346118c2216dc30ac36515b518461b28c3e8683013402381250c220d0430a88530b6e58dcb5f4853940e2b1230ac1250c2a214c4fc88651012281c0f79327018626f2503c365161d27e61e5936517e518565e28ac5167a32e44e443418c22403c30a85a913f24ebc5648a95158e26542a395d1306a58cc1a049f99fb616a44fc81b52646625c99049f993722c84bee8bc68c2b1844b5f95d10c2a27e47ed8e01178527e69d78abe8c2b164c2d88f7f157e1cbcb4146118ad255ac30a89f906ca18424fcd3af2ad518565fb8c0129462f021b0c97d0c2a436441b8361305e05ba4fbc355008209e41588013020a0a2a4dbc7bf1af5214e126825b04ae214c09c899c93332454a7595a292ef280c1b18ac892df5384670884a92831a4cc00434f8f3239cc6b5834e926f3e2c6b74935926a00f401a8f78926b55948344919830e064c12246e98dd2381c758802b1e5903fe0c280fe871b0e349ec46fb81261bec2ab8113028503b607681050835245e37a8e78921f5bec79680331f592436a4c80b3048924262b4813f19c63f8a46ec1e30ad11e0e0f285688e231c4440a45e38f6a24643b445cb88a21134079923f0e0e) (ReplayFast.packedGroup 6 0x217462a86dd03d50de63fa8c2918c60da48ac855f06f11fe63fa8c29012201ac12e98b32ecd1fd66308c630cfe276c5fb89710d9e07aa3e7c06b2bd91eae0358e6c8f4b09842b093bc8f2b3ec47fc900b11de3a923aec54b03d5109621298831da51096212843122211cde035825d26222362390ca6d11b50f7693e920b28ae0f7204ac0950982107238ec3592bb51b7e035872a8d13515c344937f0ad91a263c883488c77125c2e5424d849a166caa545f981c607aa1e1c86507861fbca1445c1a552472417845a38b825cda273c59325123e1c273847f160109166788caf048a068c0cc95eb2d8e0a842d14245995e0aacaf582a1048a56ca2f8c6cd0f7a50f2122ccaf083e0c841928dbf048a5b1a2d1c3252b65138eb9b819909c51646b9b81990f29160691d806b2b31155eab085910bad14e60c9826289eb01acbb84457abea2c3c2988b06848b4754a20853908ad073612285f10399138e00e92e308450f5e1f783d907ad07f60fe879489b319b445344978c561c22244c11528b201ac0a144618ac25f821fec2ad31550d4e2d187688127092c061809284e73dd40f541f780d6097410741c1a5a24b6c139418f92065064178413980d62eda06ac62f2be24ccc68840cf819e01ac38383b10542034e4fb8ab8819f04e416380cf046a034c9f08ce9027201ac12e80d90756083cabf85d681a733a403580cf0eb64e04297835504ba62cc5c88c1f02722f140dc8c2101b2034c1d887f5167a30742c985cd0ff2158c39b8bec819f01ac4a68ce904ba01acc5980d5019e2fb45c88c1f02722f146c281b905f230840bb98531fc9035606c8138819f33a412e806b31662e4409c862f1cda304c5dd818f019e03548a48f7d1af20914605852f2c520714424871d182d063e035825d0272063c0fb95e8831f01ac736825d19d262cc09c862f0a5e034c0668d7925f2063c0e281c083f705dc22641c196161fe209ccce9027239ec610877d038201ac0fd41c1827233a40e08c2106da2e4460f81b907562f120e0c3b1027301ac6eb81c504ba47941098ce90382302c38385d517fa14b43bc96a513ee5004148813909ea608cbc884fb1f3107060358dd704ba33a40e082d38a5a1c1a0e0cc0b038a479499881c117c65a9478b41c1981607040e291e5042617545fe96a5042617543bc89f705a6500423d42d39e2e38b418e8f553046120c7a6429b85361a246c542cb9d220b2a101c04700d6566410182050b3a0dbc383862f092e0a4c1a942cb9d2e2aa478742118042624a103d17b215e36ac77041f78c5e1f3a09cce2d063a3da209bc06b04ba069c36f80d32cc501ae103806b0baa1c1a035c20703ee04e412e813700d6061c68e94d519d21d140cd819703fe18bc96494d3129634e42c98355053e11441f983fd1b2e1604c3c8c2e840f01ac1658207078235d2103c2cb1a3a01ac0c3819703361d1409b813919d2097431782110012138c22893ab07fa1c1c24b852b2802578410482072ca50846973821103820a7c39642cb9a3a01ac12e82cb2876036425786ed12950b2e461806a841b248478f83211db107d612d8259139501c624885a680d71c1c09b813919d20974317806b00e60664048808501fe4ed42ab8c8f015e037496493e126e601c40fa820d04124564a2a8b8f17760f2ca43825901fa489c46795e70bf2165460c420d82be14ac97f8633257507d607f87910f321e846988af90a4e18ea038c085052a02446ff93170e4236ca035c06b00e227dc98b407180d64864038828d041901c609b813919d218bcb0c8567050e4fa460a82d327c25612035c745026e04e4674825d00e2122403582b111ee20f416c83b105860b2c185846127c2159c317823503ee07049f48c0928024d1490b84b12e6a445caca8b0b1aae0d948f3406b99d2159ca88806b03ee07d40e2849729665a72035d511031209743178d3d00d61eac9da86270c6218cc05793a526e64bfa244c0710e8a33a412e92d109124a8c1049159171213648e291cc89b320f456540718e8a288c03882b1041b136412e83b10bca305403594012dd901c6511818904ba107c3b08745026e04e467481d30a5a0a3416c88f70f4a0ec4161827b05960c2ca008da90eea08349328211242e01c4bdc83fb192e1d74b9a9455171e2eec1af83cb222e60c49ce859518ad288e3a2852d08a528368ac945517760f2cb73835e940f119c25649f9a8aa2eec1e5835f0d9e4d423d2c137027218bc964964f19d51d16c2987068e3f1adcc5f422f845e3dc2359c42d22b118ae31586b28c370e9ca22448b89161d1229bc5370c3514860ab87a487b31c7c1ec411b82361482487ce5b121d27de2508026899700f4265401f803a007a4decd590c7926ee8ba9178930710f47a2426d84da57ba35ec7a12809018e35e806292570f4492a492984da358247fc393311d1646bb085908403120c10048dd8c9e371a460c52f1d75222e1aa938490f318bc652458b8b1637c2429c0471b951dae3b5901b1fea13dc809476ba37a140c8fb46b38c6e1bdc83245218a42399cb7a45ab810e4b4219ec5ad26724c6c2fc4255867a29a451e876b073228cc50683930b561acc12a8a6314ca24a449592bf0e36260a2d5c33d14d21acc2d58a628ed71acc4c1833d14d228f453185ab1c4d1ace70d86b28dbb4aa4bf546b3867a)))) (q (q (ReplayFast.packedGroup 6 0x21940318c8d02b60edc4f382e315fa092c0dc959f187a49cc5da81532862089c17b81b5036e2f64bdd8c928373327c1a98861120e1eec031946b1919056e64f8a7700c6323417185dd15f9018e73d8c9f06a621743dd806314ee0edc4f382e315fa092c4b989751942056c1c8813f1d860e842fc887d075a2f640da962107ca030c05d80bf028e05243e388eb0c2640320adc2e30d2d018e4f382e315fa092c64f87bb06a62194468889500c608a41308c9902b6324cc0485ff0bfa32842a885930b621d4c61e858f07ae03a20adc1b91931018e64f835310ca0b8c57e815b1932018cc048ca080c7327c3dd88d11932279c1718afd049617fc2fe85510b6230f403180e883732344171824d15f9056e0ad8125193e0d4c432880905c62bf44f38561037232842f58cd1199a164c64984a701d106e60ad8125193e0d4c430883f235a0bdc09282e315fa279c125880b192615840d392a306da2ed40dc97bb17b1069e2b086df022e5f8c96f415b993e0d4c43288d10f76056c64c891d0f49056e0ad89e70732069c048869b18790e664f3852f29090d4e171933d15f90b8e1a98a7719d232644f38c0d04ae0e6465087b505c6164c2fe88d510ce10440f594a12fca0e4c2c4441193ce303412b839919421ed41a98a7719d2326417185930bfa233c913806b04ba62cc2fc942886a730341a98c3d13ce4c3c64f439986a630f49bb8c99193e15446068e1f193d0d4e1a98a7704ba01ac6748c9907323284606861f2d060e4c1ca8bd927c20b1c9984399981a327c4f3835314ee33a464c825905c6164c3d985fd11aa219c434435393ce0e6464c93771942303464f83530a5e157cb348c8c86a70e6464c9377181a3284a31885f11be0e8c42280e906a65dec6494399981a607c64f437f80d6171a171cc0d13ce33a464c825900d609743e082e301d20dfc64985970bfa235443383991942279c3e083a329410e664f3980717b20e54a50437f85c603a46748c9900d609740e2820f07320dfc6504399872660f2171cce919321f04035825d13ce0fb41718399192632040e295f701ca083c05c95ce87330fb46508ce919321f04035825d13ce0b8c64993692bee2f6405c83991d0a07aa171cca113ce0964a4485991196237ca1d874f0ed1018e60683ed15fa327c3dd89e703d6038c36382570dba0b8cb4585d32502164c2cd852f0a7602e44328c93191a1fbc44a806307ae12c21f6c5d5089d0dfe074837f045207140e78afd17b20fb4bf88c9886ff03a41bf8c1119310dfe2088afd03ee0e4c1bf9683181910464f38259018616c4606852b0bfa233c9138e3103d50fb64f381b51f523ddc3e08c0c87af221c640845527a607aa031c9e7110e3204072932902b618bc1f783ed1a3e1d5c57e846b188616cc1eb8411194211a403147338dfa326236ec365193d14ae3dd8c9e889f01ac07bc0d92ddd018e2e4956d09be4ca4af882330a561e443d08063173e4f7c258844f017201cc07b4697827e3b0c7ec46518812118ca0f461f8bea2a1c1bfc52f0c5e01ac30f82ab010a02448a6837f2981187e035852f2ee6327c29d8c8c8b13303431783551c4233a409c8737193201cc2979486894f06dc83d440f8f3612ecaab8d30872329b41c843f5acba01ac90d43c185561d921c8c3c12a86162437b883d2c920b7c55c4369a36a42e4aaf8eec8397072c1c7435d90261c22179c0651b610ad682d91732f665a64b4842818ca210dcb68427f90a6619a07ac06b04ba1484c14808b235503a64ed81eb01c63184074835517ee605c42e92a905e6219444a87f5185225a44b68c6301ea2e8c1b6825504fe22e462f809f18b620948fc835c813f177404f427f81d203d45d1836d04aa318c4ed81eb01c631841aa8bf7302e217495482f310ca22543fa8c290a5e4a0c2a196b7104a0d7207acc6313b607ac0718c6101d20d545fb981710ba4aa41798865112a21844838847289e0acc36787bf053e0aac3fa8c2912d225b41998717081e09fc1b782fb0e7a059c1b483910a5e1ccc33e8281026e17941c580b901b62f4455780f51fc60ad4c0d428193b607ac0718c6101d20d545fb981710ba4aa4179828104fe218441f944f053e0aac4b4896d07260b741fa8bd1075a5eec632874118b90fd634b861f056a1d1c9008810872303a41aa89db17ee3184c0b837990c2241cb13436981d20db45d189db06aa1fd461482f724fa50c462d85632f920fec2048c6106bb0a6462a4337875a4bd2074c1eb17ee0cdc4ed825718c25a4c43188f30d9e1efc37180e904aa276c3fa8c29066e31843678bf704ae5a4c42e92a9120609f443287ef012225ac33c82b1117a0b5c073949502720fd4253433781d209545fb833706ba219442e886311a21fbc95488f317ee0da462f87c113b6038c63087f90d9e5be4be882f3117a52c43718569017e190411043698fea30a4939976686bb276c12b936518c10cde3fa8c2901d209540488bf712d60e4c09c83f481d32fdc074816725722fdc0748c5f2d160d8c5fb40e984a60edc63087bf06f20da45d1835d079a2184432885d108e4aa444a814b0fea30a4630816718c64a0c2a187170fb651ec8fc8c550d9a0a9439e80e92aaa0a644ed40e985ee03a49e88e4505660cdc0d8839117a10da61bc825302ce1fd46148c6325060da4a9791f928ae) (ReplayFast.packedGroup 6 0x8f413f82bf1f3a386a15fc27f01aa1c1c1578721047a02c40068023055a4cfc184973f30bd09fe06a8707055e1c8411e80b1001a5d0414b82ad0a7a515c1b0423d801a1c1cba080d5055a456476e8307001a0ab48ac87072e82008c06a8281267e3f640b982550a7a01e49f98527046631dcc2e416f81aa003432781070dea36f429e40b787320d62054c00d0c9e02a42259243230e3bdc27c40a98cda1024345402381aa02a401182ad0c9e514414b940108b102a60b780d5055a00343279159015202dc345950d0a8231c433596512b7102de00680a9055e05bc00a844b171a5e9438340a9855a03540069159016e14f405580a701520354157816f0046008400a800d0c9e09fc52a844b29e22e3435495f12d4a149205bc00d055a45640b780230042005406a864f047a14f413f82e32d4a36f423682bf016d0b8e3a99756847b05bc00a82ad001a0abc76e83db247e112c15183af047905be15682810cda1c8422383d70c9e05bc345840901aa003417180d1140d111e327866d02de0354156802308e60a5c31e83fd8dee11621ebd5db01565af20b7c66d003617cc1fe82a30e42193c345841f05020fec06a82ad001a19e40b7823da276457c82580a12d223d7405595da82df08f44be88370d9a039414c92a1112e223c0b787f111ea0f5c92286e30f5a1efc3039655172e292c42185cf09e203ea222c6070c121e44b26443781c65f942e985c110b910a60989616881b53a491b804f05d10f6e00682ad22b210a48a34309918a095211dd1591fb23f5c0b9888881ab0a8c06a41459eba077c89540d5855a0034a5d80d50c9e0a5c31782ad001a490c345918718e2320c392866b0cda237443f94350bd6082411d40d58c5e0ab4006864f088e051421b8445267e013496892db28a2035416387210d0e0a5c98b840d0e0e193c94e83db0611103600682ad25b618bc3278b7104220afc7e64309a7ce5ebc18443dbaf2e1312184c40d2b5a12bc3ba86a511b903560a28437088e4cfc156800d088a4b4418480d52f8e48343279451052e4c5c14b864f28a20ab40068679141a2ee476e915b215a455c8a387a321e10356317864f0dea52cc083846901a90c260a292cd29ee17920a2c1450e0e111c035862f055a0034327867929ae11bc39082af0d0e4a74a28940125ea41946be83db317e0c24c2793d887b74b6c0358d9304c228345dc83db19560e845599631115a592a237c44700d60ab4006846e828b111c03582ad001a0514237d2d102261caa0a2c2ad0c9e514414b9317001a4b3438387772746535c3bd867905ba05144fc8f67227e45020a2c44700d60b7438392cd29ae0514006877727461dec2598ae488af1c143ac8aaa888f0ab40068d4687b7115c49d4397a27254dca97427fa9de0f6a11dd11523160c6c843400d8546193c11d862f001a5f5c13f846f0dee111c20f94d711ae1c8423f839688df119408342d18eea1c1a13fc27f05b20b4213fc27f29ae235c390823b09664b34c5f42d18e0e614c32787090dee535c46b872104760ab449f920f259a12cc25484e5240909fe13f864f05a21c0c6ac86010f890b4613f97d70d0e535c46b862f0476193c3ba89bd058e1a7213fd7d729ae235c390823b0c9e09fc25984a90dee0b44b694459b0920d621ebc6cd07ad113e07286cd253e4dc201dc03b1f590d4e750831f1d9509fe3438e5284775f5c327841f088210ec317844f047629b413f83530e8a61442f085d90ede1dd42bf846f0d7618f437b96eb055a0a5cc2482ad0546164c33c98bf0a4627e4a4d4353887609fc11d844f0c5e193c2ab97b1098a1bd411a98531a4909fe11d8a6d089e0d4c220864f094e155c947877d04fe0a8c4fb845884ff08ec253844f14da0d4c220864f0aae1df4ab4928f04fe51b415683232bb514ae2bf9615004211da253c23b094e50049ad44b18a9a0202253c23b14da129c3be871e894f113c32787030f8a356211dc70706a61104390834506a6614c2208721122a1a1c227862f0876193cc06823b0c7a4a3437a8145045208cc9d296d70ad508ee253844106a61c8448a9853301a113c317843b0c9e18dcb47823b045a614c48a82ad052e0b74b6b8de327ba0d441b044a788820d4c3908915253211ae31b93fc889f0d4c21d84410c9e1c84227891508d6129c25894ef0e062e1c379928d0b1a08a411a90dd0c1912c6235872108820d4c22789150abe4ddc3e18d0f0c1a385411493fd2eea58fa253d401253111ae1a9844f08821c841a2444f855a1a1c39083530882193c227846b251e62fc98486f72dd511ae3838353089e1c842b28441278a11aca00928d0e3911ae14b862f0c9e4ff431b86f73091113e3be87210aca0d4c220864f052e0b741cc83592d7910467ee8da88733564cb334397896a0ab414b8411072e0e648e8908d2dd24322208d13b228e412cb7490ac87af1edc371435386a61c84327945105460f5c88d831721190f5e1518353088e10ec220864f052e514420f83970733191cb488eb520ea409c82088d30cce0cd447c886a872f41a418b910686a7110420f82ad05466292171d28322b10026004813e849b290451a839713f906e61d693d682b7506c946956882a716c4a254063981a1b744f38063191a327c1a9886511a2056c2fc815282b7326429d873282a7327c1a98861108e)) (q (ReplayFast.packedGroup 6 0x1f404a87070eee358a04ad32f00d6130448c86bc80fb14bcb24804d006a01ac91d8143022247f4137870727be50043bb8d63076a0dec14d86bc806b14bc137804d259a1c1c9ef813f1bba52fc65e9741312a5172012c00b00fa5924011852f004a04ec22840258046592432b945107ea00d404a82a12096065c012413bac920134011865728a20fd401a80950a5e0b5c825802500d6064c317816a812b107c1aa82d7204e410484283350a1a04ec83a40398c82423201ac3f52c92107c32b9451004600d401c80951ada04f4322951311c21f2418b911307d6443a04ac35504ea0ac201cd6490cae14bc011804d004a01ac31781430042044c01c81970326246404a8450807309d4b24802302760fd4b24841f0cae514429792cd007100961fa8657009a14bc09f933b2802009465e8d2f271214f209dc439056100d61fa9649083e4cfc32b852f004601348638141215a0e440ee813b267604fca009459004a32f42e882031a5e4e243388f3f095e4c6401a847d279e12f46ca41dd8046592432b804d032e01ac0c9862f08a205ae0a18da70042044c04ac707020a1c2417a8777012a204a0a0c65728a20c5c852407d801601f4b24413d862e446203ec13d00460b5c03e9160827b01f416b9159210e195ca288317222901f601182d700fa47b486290872c92107c1558dab1e0501f6011819b05560134b24836f0486172a01cd0ad22b2455c8ad90f1090a451a005c03921b60b148b98cc320d20c8489d803921b60b14005847f058e0a0494796eb00fa045433a80b5122a160c35382911b2e12d40d091b7198641a47bc9571102e1f2401191b52a563bb4aae919d253612f41e48919027e372430e87c4818b1bdc04bc019028101f601c90db058a330c834830d22e5002e73d803921b60b1c1408097095a1bb41b891b7198641a47bc9571103623b440f87df126a0b148b98023236a184c36d86d900160b8c0e99347027a3fb4776807d1a5a0c8409f923b2276059c48c816b1f1612f48ce407d998641a401c90db058a18448b9400b850246dc66190690072436c1638f792ae2207c3f38935058a008c8da94ab018a074c9a3800b1fda01f409ec03921b60b1c16293471fda074c661917320d2010491d861080fb0a048db8cc320d200e486d82c71ef255c440f87df126a3bb403e8167027d025e14091b7198641a401c90db058e3de4ab8881b11da207c3f387df102e226491987c9126a0b148b98023236a09c40f891a7016a1bb435b81a12dd612d42b981cf06d252ac11c80c503a607949a381dd03ae0c24005809723663fb4309978b26ba045436d86d90c421a448d784dd0a162c44c5c813d21723bb4aae9715233a107c9b743698072436c16382c503e2469c37683711cf6008c8da8281236e330c8348f792ae2206c47686130db61b64171917303ca185c0d0826503a60e845768b37278a101c5fe42e3850246dc66190690072436c1638f792ae2207442c881724660b148b9802307520c8489d843705c60a4c1b4430d864e3fb2184c03921b60b148b9876103a62bb20f8c281236e330c834803921b60b1c7bc9571102e49ac49a869303e20274245845f0c4649c48d9430786f20f1a171ccc320d20c84155913a850300e416490da807300e48db828105be45ca140c039236e0e4489d8cc3064241a201cccc320d200e48b9830905c60a0201cc039198641a432482dd1ef224d47d042e3860e3de41bb8cc320d20b8c184c32122750b8e17183071ef20b748b98cc320d2008c8da8415102e48cc14990b92ab60ccc43f8610860f330c834802f007219247d042e3998641a47f682e3060e3bb401c8cc320d20ab48da8415102e4984a6e8f7906ee3fb4661832720d10c1e1558cc3061241a2171c325227500e61718371198641a432480232b8a1bdc8da8fed00720c1c89d95c9061a42e41998277102e48ccaad8280860f330c83482e306e2571418342e385c63de4883837306ef0b748b942e386e2330c8349571103e206c3f388ed05c6026c01a80b90d560ddca5c963486ef4b3448a4309a2760c1e1928fec85c7330c05c8376857f10cc6d5428185563bb213fc09b282e363a11ed35711264d0211dc36514dd0736ad08a4c823718d4319811b039905be31780130036007404292db1f9905b64da80c315462aea0aec3c92536163a06ac15d06ce25da054c545171d008e23597d702de08f4383800d02da5e94390862f055e008c327829701aa0ab433c81070dea09fc8ac8edd0a7a02a41ec8241047505be1408707001a05b4bd2862f0c9e0a5c06a82ad2fae0afca00816e847b1c1c006816d2f4a18bc327829701aa0ab43b78775120a08f41f782bf0502008c06a800d0a7a01e469942bf8c5e09fc8ac423d8c9e05b423f82a30c5e0a5c06a82ad04fe193c383876f0eea241420f82ad314905b631782af0e0e1d8406a82ad001a08f43ba82bf22b23b74171830704aa05b407492832572153c054965518f230044f08c59096e15a2183c62f055e193c383823d0ede1dd4482800d057e0ab476e82e308961c84aed929b28022372171c00d055a456432787070ede1dd4482877d0e42008c06a828129ee4cfc7ec817304aa4f24171816f0d4e1032171d3c50c1e11ec23b822d0d3e132215fc0d50c9e0a5c156862f04ff1c24a0083fc847b1c8415780d5001a) (q (ReplayFast.packedGroup 6 0x3dcc3208f2b193a0a4c79e43eb855a463a1edc9f7188d0f5e01182b0870f5044b5a4335a13a002a172c067127d0b563568710833b5324256418b833a062c1c38d5c839718bc01f82c7039503de2ea80f6855356ac025426f977651541e5900f1bf102a60548bba833f019c383411b84123862076c3eb2399031621882ab1e1100e63228038811b199402ec295204d014e0628f9300ba014c110808d1e66192c1ef893504ee5a447c4881f083e21cc07685a31f2210b422340ed883e0234799822107be3c7428084fb1f223e3c006824500ca0b9434c85170116067c08d80ed27e9031602e808d1e6608841ef96911f1213f428184f71f223c747c7800d19ae091202ec22107be017448a92971f2e014c1578f95011a3ccc3258935018a107c1378f5d04ee1f5440b881911c60aa47c1843d1f220c9427782d485531f2423f8221011a3ccc3258265079e198c72086af102a0a5479f840324f612d4268852b1f1d09be1558052818b014c225822107be017448a8053055e3e540468f330c9624d413b881911c6031479f8e5d1f22168c1eb40c5852a014a02ec47f04420f7c329805d2ea6266202ec221011a3ccc32583df126a014c15783911eba09dc40c88e3102e1f2453687790ee61db435f8f932b460f6c7ca847f04420f7c72e8f9109ce12d404b8f83048a01744634097881e0f8a029c33504420f7c00695d91f2a3a540468f330c96014c47787d52d2232747c1847f1e7e09bc1498f5d018a604c7608f8f0dee0c9427b8f1d1f26395404b9296818b0234799805304420f7c00695d91d2a192c64e8f3f1f2a23bc7c182931eba09bcb48847f0faa0aa478e8cd71f1e13dc7c98a6d252e0c5c0628f4e866b008c21482211d2a3e44217808d1e66192c02983df08a60cd43ea8c9d09fa3cfc7c98e551d8110a61108e951f2210bc0468f330c96014c3478f8287b70a5479f4335844210bc0468f3307be1f54b4885ef0a024a5c48a82d59f1e553c78e42a9811a11a20b8d4011251023614f8f5d05463e54029822105420a3474a8f3f0062199402c95390fb248cca2483352c8a3d3a029c2d500a63e440468f9507b63d740bd82a91d29023604680531f220b54397846e80a70b5414f817105aa059c7ae964500a505c616a81711e390f6e14f82d482e30a7c16a8f5d02e210a216ac08d05aa0d9c7ae42d5855a3e541c88f9704423ccc32583df126a023413b82ab05263a54aec8f3f230a1f54b48807f1f06153c23f8915251e04947c8934b1b71023616a82ab05aa0a840468f91001a3e54799822107be24d432182771032238c7ae808d1f220b54110800d1f2a531c7c1973907ad0b9621e800d1f2a0f6c11042d5811a3e440b38e9508d63ccc16a8f5d02e23c742398f95090a4cec110864b07be3e4c244813f1f1e0b9427b8915096603a2244ccd727ce3e0c2859266890b3ccc7ae83211ed911ce0068f9085ab11ac15682211d2a00c41ef95d91f2a3ccc14982d51e7d11ae74a8167053e3d740b886151e3902360468f5d05563a540b98f1d053e0aac74a83911e6608841ef82250bde2454947954f1f1d02360bd8e95054205ec74a81751e3a059c11083df126a010401182951f2a3cfc04684f3297e3e3a223c2af1f29088622f8f9100463e542428f5d08e63c747bc846b05423a54223828d1e7e20f4110864114da3e5a242c29f08d73ccc2428f790cae11cc78e870b08d5121679984731e3a0c9c7b644739ef200947b6811f1e9e11cc18d8f3288e73de4012811f1e9e3db418a846f853e3d7222fcf7908be025421a80251eda047c7a7846d062a3d72236c657009a066ca1182150e0e2f54c10445f88be3ccc7bc8f1d0cae5144235c31f1e9d11a61928f3288bf3c7414f8f5d05ae0c8c7b64459809a1222225c2ab1eb90b9632984a105ca564c7a742e587223d7418a83171eda0b947994447824a5ffc016842985423a521e1c25701c60f0a206c54703d50ff69b7841b0ce64dfa1f8c0c301a90fae68c8ef9084e3c1a1f1c43d0792146c17943db998236742168f911e3a15b427d85171f1d0c7692090650add012e02588551fb20c9c18e903a87870f0ca5043d9afaa402a1ebc3251e3905260a381490fa50f5623f8004876b492441643af9e664234249908887333f84843437b80165af41f14379828a3f621bbd0e909223d1a1b9c6470c86008c8fa4369806e5642186c6a11fc50c26505812d15290bd609f8fd905c710a4705429b82621ff2138c76707464e1a11cd0991e6e124483741f18a9203a20eec255025a15a20bcc62707e105ae75988c1212905064fb8706823f013408f413b94da1c1c20f813b225605ac0a082c321ae09a40228ee505b23db4015809b008a3b9402683f523120a341ea90b1027e050c0b381010f9905ae03580b0828304ec09ec657093504ee011918f083e04941aa829f20b604ec8c5843522fe011477291910c8205e209dd05b083e011477291910046463c017852f0c82013409d93cf267e5e941fa93df312a51bc1498c9d216104ee332829321610256b24800a80fb0b1c87040258016592401282930016009401a82970cae09bc10a933f086a110c02687070c764f7c70e868d00d647f41da40358016009401a86570e16445416b803522b20c5c84340358a5e013401a93df07ea625201ac04d006a01ac91d81430226) (ReplayFast.packedGroup 6 0x28422d9c5030fed16c60328982896f240425b45af8592365a2d5c0410df50d3e3cd834e85030a048f442e785ce515a2adc55b0a7916762798cb288cb59143cf43ed8c6e11920bcc9d1187622e45f340ed855a0fb420f825d00d616742d582ab25b25dcc07681791a9116ae1558aca8b3b01ac255c0f70e0d0fb638382ad034601ac1f6829f09560ec426a44d7aa66002c218928a8957107cbae4447ae92002c782958f0a06471c06291f4861f0e8c4f642df80d606aa08ed2d70239088611093ab00150b26164870684bf135cbe742139dd2403c18788b083c70b7c170825f05b616742c8839100a6078c32a800b0ca63954223848f095602920f1c25f05b616742d58a6d01ae0e443558e550426078c4cb83d704fa2aec4db8a968b57097c16d859d0b22003437b84d5278e1b1caa1425f8b3a39542ce825f05021b14255c6c72b25097e2ce84590b02005412f813f04c20efa12fd37704be618c6e484ab2471168e43c8aaa8b3f5a6c920856106b116761c882db05be483a2cdc02308a5164638386c70fae166a1f1c3e304890c7695b96f885931b1c140cd750502166c5368289894216441c89753052a0abc32a82e10d12014c3b9877b0eda128405286bf14e2568c04b824502d90a0653682e105b6014c1448023278e35d414086e107225a6cac783252e910a069e38281091e0e443bc82df07350a2602993c7050235d4164848f060a0b7c144430587221de48ad42898592008c1c88d750d7e1b0c1e3859b278e0a04029848f05121de4782816d0b020c72164c02305be0e4415893c71aea0e4416483c70dc20914b4c86772a222abc18284848b3729b4170937d14da35d4250877b0ef2166c3b9876d0ca61afc2cc459b80a654748c5878323d5166652a849b0411165e48f821f28951636af18293248116261f798b6888f111c8ad44cb895a2434953439b8736132c828832320bd132e193832522610e6e7db864d1fb102b680e839b04725e44248831f01590e6e7a88f21063e3cda1c5c56907362f32187c257133909ae367843680772214265803a80ff3f0c03f9016814f146c5654027853e009c16e838b13ee0b1ca4680a701b6542c33480492afe343c37b830f0cea1d54156839105560a4c704826b0f264ad435196a52c12588c8fc8589197e03a22c4c00b2f42135400586a128da5a42135c29305ba009c1c589f71a1e19d437b830f1c120aac06d950b058e19a4024957f0eaa0ab41e486190f860b741c8826b083e61ec20492b108a6002c1a290e32d2215be84780e887171d54163838a804f0b7414f802701b6343c2abd5ab1571061e55681868a9b0c6c7e34027853e0e44013820305ba2ae2212c62f084914ee31798ae878f18bc1e3431d8c5e0c72295c62f2f0108de31782368a4f18bc2d545258c5e18aa108c62f0421144631789bc892f18bc24b44658c5e1192043c62f010d143631785d089f318bcbd341398c5e04e2083c62f020d13c6317938889cf18bc77144e58c5e2ec226ec62f309113463178a2c86eb18bc1ba44c58c5e35f2253c62f2f05126e31786e4891718bc39144898c5e4192242c62f0c59086e317821a88e718bcb98446f8c5e1442235c62f253911a6317922088970d8c32e42f59166392c17a444188820ac2223d089064a4022210cffb0b5e10842168ffc885704ccae04429885a2e22212c7631af9045e08b80410dbe52fa207c42d2d210fae09d9648878f04e4001430d884a442c882842b1d9509ae2b8976c841f379c0f541a781862b420c3c13f0619035e0318c51030e2b645f780d7034e31340d4c5472cbd035e0c380d72a2e1a5a0d3c18715b22fbc4ea826118a2035c031813306ca58f47ec8c45034e368a0c3cc5100c633a462685470352061c62641a99712083c67480d704ba01ac0ac81a92d9e5862107d51718a2035c52b95c7041e314c8ac856d0ae22fbc1d1806314ae035c1e382532a6a0c1c42e885f0f0e2e7495488df23a6515c2da859f04fa30c462584db186a37dc5a6420f81624ddcb2140d780c60d5406b820f189a2fbc940825b10ca23441358ad918a225e41d88c5284d70d541078c4d17de4a0443288d100c64c4c628420f99d2083c628806301ae0e4c1aa8ad902662fbc1d983c7047e2184625883f0e1a0cb2107c06301ae0e441aa937715b204cc1d68bef179e58940da826b2c42164c2db80b9186238742594187ad162fba06bc35501ae2b640c3852f17de33a4b458c4c830f035c56c818719d23134035825d06aa018c5f792811dbe219461888d107d6314c2ea82ab25b2083a1f5c9d519d2313412c806312f231420c3ca5717de018c09880d715b20fac7f18203030d0fae1c8839507462f3c6298027188d061e129806301ae2b641aa83c510ca23440c38c4d0f825fea0c3c0631b924ddc6258c530b3e178a06bc0d707422fba06bc1d300c604cc7f180d7017204fc1c8829f05d20fac00b818706da58ea0c3c1d300c604cc7f1813f0326061c4ea80d701720e440cd829f05d2323c0618c3118a20b0438381b1199a4c8c62643eb827e064c0c38c8f0f3a48ec11a82c1a8021c1c97a82c081af074c03181331fc637a409f816701ae103c1f540d783a6018c0998fe3027e2754125819323fa0d542ce8d9301b6035c16383b9046a0e245e781b503ce201442f83c517dd103e747829f0722))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac054826e82371bdc3848657048a046c00fc2ab17120dea007c0210b0a1df41bb92f50dee1c2432b87790eea1dbc1a0857f0b8e008c14082910586500423c8593003e0a5400784490a5e03cc1c5836f06c20bd21c5c021020a16143948d37097e1862079cfeb060614ec2b5400f8dee500423c8105253610246af901f2706003a00fc6f70e12195c9a1845301e6007c22e84bd094a4faa1bbc7790efa1dd43b78341004215fc2e3802305020a44161872c8523500423c957f05d2196407381710542085494d93432d3a09142cc92b30716462a140c471016a0ba432c8da8823751c42b3811a8043500401041a18016014ca0d92b30f1a124494581df254a0a02010c1a10efa1de494696df03421df414892e908f60084ad5928d0682176410a85cb197a598caa9800286831dd43be87790b8a173c9bb81a106820ddca00829108f64ba400a80212e9a56ac174865902e24a6cc5f8245051a45ac26e8b89155a44aa1bbc5cf0b8a0b321a0c5cf0b8a0b342e785c50efa06841e3432b931e2a3c5488a8b2fea2872126c647249a23ea0decbdb049a06f45eb8af68603196496b8708859f36b48e74269a16e42f4861426798ea277cb1e8c6884a31b5c09e40fd81c203f211dc49d2e39026604c882283e3039407194332cda607c50740cf948e033c56241e39e760c7c78a41e1889608ec51f41d187e255ea0d6d14320a645b40508f6482fb084c16f8efe815f02bcc40413d8016047e76e82a1023e009409e411f8cae514449f40338926078401994e0809f05f4895802b0c82013c8568deb04ce0164332923f08fe125441e914b083e0f4c04e8693023e3f641bc88fd0fca1ad43f487dd11ca189436c88f12a7a2234341411f823e141473d90f1237e455a0bed12b009e48fc23f802b0c821aac689915b03ca51d416190d282db2e945d38ba123f22e620aed251275223bc3a8415780ae0164a3c409b8e0e026c0cd97e082a3032c2b480d7139e35940a6c7bf2a11048e18b830c8137052c6d1826119d2026c0d681c10b225f840ab83f306822e2456e95e101675af416e912a813709841df814d03c605742e88053012a00dc1e7812307e606240a58da304c233a40b38cfd034202ccaf096bd25160ddc248816d04d2026c1fe801923a2050c02d81010f9502ce130818919fa1744029809502460fcc0a58da30166135c9458491298655ba059cce90bbe048c0a58da302a205f420d9845022602cc0e841e38ba2048c0a58da3313608d40be83f32ea64a3a0bec14b1b4609840a881051a91053609185d10296368c0f18417012a053494b815082bb1714383415187e6052c6d195e1029f0034122414d99d245f42a48d3c82970664bf087068197063c38393770ad200045fc8c010196150c0a6814b115e1ffc124414b980200045fc80cb031e1c1c38a9483099a052cbba8bfb0a6e03a20a5c0e9045200045fc80cb1802063c38387c30e2a14dc5fd85c50c19032e12a800117f2063c38398a917ca300459b847517fd00060658be500021c9c4e28c010296382413e8b3701c620cc5ff414ba782032e000818f019649cc12a40cb8002063cadd83fb23f22fd44e280cb1006223c14c8bfe8197052c0c787070f8603a400095bb0abe032c2b487270b2616843058bfb04521d4c0ae414b8e0e3004074854f019615a409781670002063c2af8823029604fc80a85c50461052e2b48cef17822abc99240cb938a063c2fa80cf04aa09449bb8c0303a600041998c010f5e2ffc9e091f92b762fd41fd80e50d9a509c25c8077112e223c41d87f111ea03ec371867b166e27649e880cb289100060c78ce917fe15a45c5818f00021f0c074814b18022fec3db85c5073e0a9c12a414b8ad200044e28b3701c62e2c0c78c0102961584180414b8776095486c814b0a9e05f2000c569166e1b3c6018ba91716063c600871700022fec07485b92c0a0fdc12a8bc1029e2f9433f96e10a965b0a0a7d1f90c2900065c587171752300c59b86cf0776063c3a0840100020b3c33f9227029e07c45f2414f938a03941dd895d12be33bc0db925101f60cac1ff802b017605440a7439f8ac24e8a180d7e1031d07c68fc8bf4824f049c0f3418f966e2ff41808255138a257c4ae8bff03e21b3c07183bd04b2569c18e98352dce097c46488d500ea01dc95492c712061a5404d839f2bf6063c3f1439f87fe0f94aad81491051063e07181b50366063a0a7c14f0f950c065fe958b17fe2cdc36789c501c6059c12c895d12be569c18e98352dce097c46486412552213c96389030cca016415c8a5318010ae634a809b005602043e587d90fba498440a839f06020ae230ac1cf0122098467487a50a92227a309d2852b4e1e2c7c2422187c20882308cd471c3518263c586c885ff0bfc92c46078f7e09aa100c20127e118065248a471302282c492892714621ef42fec71b0bf917feb18839507422ac22fcc39507420d8c4f945f384ba33a4a324549845a24da19ec5490679161e3cd85868b8303642e045eb9c9227222f0c06723f50026101800889431284bce43c78722252a1a7c78f069d08461d883c6802f005c10843ed8c520fb206dc20301b5174603588528b9701ac6eb45c789424a42051c2d90145004603b8010867b093c19e4135806604d22c3c7990b0d117622e83c88b832b4c09c45b5883e) (ReplayFast.packedGroup 6 0x1dd43b78097003a1de400f85cf26ee5d7484d8001004200f494796a3252a542c03781670136118464e989b0eb60a4c860406fa6ee5d74947950b00de15b4c42989a80df4a3c0138a592bb500f69bb85cf0b8a164c0748c2d0ad206dc01e8255025e054201ecc2d01d24ddc04d84612daa30ac267826f20090086000801f0b9e5d749bb801d0ef23544010989b01d659ac4d540218b9e5d749bb801d0ef21184a7a928f003a171423091d52d4a5d5428580d726ee173c2fa84b501d230cc2b487b704aa0a9c0b6829505565ef4abb4001803e173cbae87750ede025c122877921364ddc00e84b50efa1d840058021086200f43c28053252e01bc00091912496460a000c2f307420002037d87524963c2201ec01f0b9e5d7400587610ef200743ba876f012e09140108431085a2ecc9bb950b00de106c2b0802729ea579494a8e1a80430084845401f8eea1dbc04b801d096a1de43b080a7003e477454c91f50d26192435c924b11d6014c93582c72a46439a00fc7790efa00743ba876f012e007c2b880a70ace02a401e877d001602549ef86f7142500f636585670ec20f7c0798245082600f48c880c502030c848af403d886200f43228277103623b472391831e020c84193973703463f62079c3df0a5e164c07980a12d22014c23f9569090639f4193900081e7035c8c88d4b189e274c5a583211bea10dc5f640a9803a130c28d8618814f007c2b387750ede025c00e87790ec2029c054810107be5a8c25a876101e504061ef96a319b6563c83f908d17661a6420997370d265e84b56824c8153029c25a801d0ef21d84005907f211a00e4a7b924b00a5029e3ba876f012e422a00fc7750ede025c054908b003a1de400f94f701525a8c05384b50ec2002c21680f3a0fe42343498e47076a248a054c0a7003e53dc3ba876f012e00743bc80a929ee002c2168a550efa0824a7b801d0ede1de4163969108fe55a401396090e6e2ab2054c761001600868ee8a99004247d2053c01f29ee00743bc876100dd025e327890480df002c8ec908723de594c010c03d1c2d007e25a801d0ef21d84029801f23b2421c40691ee803f014c3bc84b5003a1d8452a8023003e01acb2480950f0a12b49478c7b0bb25edc2b980bb0042492c22d91f524d621ac72c4021a3ba103c83f401f8ef2008c02984b5003a1d8400f80212eba4a3c0058c7b01d21404800924b2019008637a801d0ef2172425684ed0cae331a00fca55041200743be877925be1e84263823504164e040ce8d24803b008c0079401020a175424e84950b9211fc1a087750efa1de401080870a2a029c30c881302e2007420d851b0e4e01bc2d582e9003e1b5452a800b07322ae4216864d0316457200fc171003d01be20d851f0e4e146c04b8b8900160b3c6e984f30bd900763ba876f001e1724a008021010e02a405381710baa12541a0801d00ca47f403781632c2a159c104811a815311f400d8d30814f12ecace8d00810f003c24a808708a600841a0876f0eea1df494d8619102605c422e851b0ad60db41eb8347241d021e0108065001e12742e4876f0eea1df43bc929b102605c417480b52b5a1bb42048d5f010e5e5c0e39612810f1bb404793ea804300841508021001e125412285d5093a172423f834108aa1dbc3be87790b26426c17495ad0f4e08c414a8087014e112429780910ad63fac1b7835905e9029e03980a7132e27444eb8547265a270a053c0d7268260cc464800b126a5dac6948b49152e07ac5a788b707ce5e24c0c85470e6221ac26987492031021e17482b300e609140438ad715f62a6c5878b0d133a4b1c41a87fb1bce02444ff40879dd20ba4159824508aa021c0318c91187607ac64d89e508924b1c29788351072241c42d857d0f0e48d41b3809114f1021e17495ad056601cc1228087195231245ba8ca713d64b1c41a87fb1bce0244541408785d20acc122808701ae274c5a592c710722024b088bec810f0ba43d380b52136091422a8449014e5e5c1198235010e5c12053c52f036e04cc17482b30ec2341c079890f1fc658ec1d081010152246c2bc857d09a61e043c48749139206849628b7b163a2dbc71a80a6834320d441c88a3101214240f48ee701763ffc32f8fc4815322ec451850907ce21d441082771f61029ebe38a168043003c24a8245089a50042ea83410ede1dd43be80210cb21c2410a86f52d3a16648c582c306022ab2010c00f092a12742e4847f06821dbc3ba877d0ef20ba4ad687a704621ba484d844d048a002c0d083e727da51c49f988750f42143c2b887e11042059c25882771d69003e3ba877d0042171c007852305b2343c163957f0aad025e0538cca801f1de43be87750ede0d04010857f0b8e008c1408291280211e42c282c306ee4bd437b87090cae003c029800b012e02a412281a128e24fcc43f857102ce1e5413793cd1c0a1f52137c569026603a20d0c56704121562054c0970682003c01085850efa0ddc97a86f70e12195c31f87790eea1dbc2bf85c700460a0414882c3020a4a6c30c80a90e4e106c2b3820923fa046e5658e188153002c37b887f08ba2b2c0d08e1901d25a447d940978682003c01085850efa0ddc97a86f70e12195c3bc87750ede15fc2e3802305020a44161940108f2164c0398d07023612f404b82f3104658ec00f91d50316)) (q (ReplayFast.packedGroup 6 0x4002075d66f260617a4a7a82af251e1e3423b847b0b061a8436983e2816b0aac9bb94f500ba5d7448a81ec812703a412a8569025e032c557949718f227845ef814c8003000429485412ca5023e0478c1f03ea272c61180930b9202d456493b126e6301422a80e50be24d5c29788970fe203ec92880b900e61f3c9c840b59846023c60f87bd016a06c40e7964b181e04cca3440b58126308c0478c1f139657c46d28455180a08f4059c5ad181d024e0478c1f1396308c0c780b301262b22059c08f031e307c05985a9181d02ce5ca84cd038a1734047818f1846307c0fa92bf119a228c059967f181e4e4487540b3876207da049d82f1681023e0478bc91846272c0598c0119d22b240498c270b8a030cb258c0f0b6e04cc05a813f260e026a05acf2105ba3f8a059c0b31cf6309a059cc2309b630144e585c3011e2f249bb8ac9036a1b1c9e28393016611549ab8891100a02d40998c0e816b272c9bb8ac9049638740f380b9096502ce36393c51c3a170cbed408f816a37ec05a81cf0ebe170c2c7845506e2309cc1b808f15923b24059833324b502d661180b5184e30040e7875f13962d0436780e3278660ec56488f525520bc415983ab071d02d60e7875f2eea1f0c2e2959b03720cdca4686bf0d861c0409086b708de122c70a40b39396092c61187b11682038c9e180cb09b630149ab844f0f522004b658897111e556c3f888f5104e03ecb7f922f29b9023e4e58c2305662d0496388392552225447a93573076301426d80ca811b01cc09e83df016500e6150904b007201cc09e841f0fa900e6039800504a204f48ac84f307be0a84536841f022e459489f904d0122045c039813d027e08140508f5e806f00749ee4017ad22002a002c037083e001423f80392d22005a01cc443001500de221800b00a600dc20f800508fe110c005969114da0aac21e916b052a0dcc01c904a802f0b6400b403fad7a3f642b4877d02890016044808f0122001421e844314da0aac046803f054229b420f837b0bca483c05a83b90dda19349f593cd21b10236005841f251e5a44065825522d60d8c825403f855629b404880050886107c1508053007e0dea01cd69120ea00e4813403f9c3634740e840058556110c00582d9002e29b401f841f01225a44046971d23960014066c32528d90236221800b05b2005c20f87d52d220244536800305ba033473e808d2bb65e5437a857f1152175a046c0cd1cfa0b640468016819b0b6416e80cd011200fc0ab844314da0b6400b841f00165a446f1808d85ba1932032c7770301017653680318b2200c43838a3b05c2014c0a787071476002c16487c30dc2123c1828a590ef24682018c3910592136401887071476002c17086e10d8e014c247830514b22e2404d856104c214841fe4031806228ec38340318e0e00c433786730e7100c624282c90f861b1c1c8975305121bdc2cf834880530ac400bc017006210f483a800d00fa31ec005841f00520aac14a904b204e00e4170908d2d4613ac00e8706807300348458663175a0f9c435923306b659da018d08700620abc7d8908b00ba1cbc07e4031802e29b4846841f00624cfc157800b0892046c080403188fe005c536908d01b200c40058e7b004a52d424c80452116341c83f803901d500c600b83df006256948254031802e29b41ef9087083e00c4011908b08921cbc04640318062008c845403187be005c536841f0cf205442244017866a0f7c1558023052a412c84590270cca00c4211847f09c6421c1cc91b100ca005a018c2ab05ba3ec4825832320b500a60188eb5055600c475a808901225ab401482dd2f46055e1dc920e802f00a4b5680311d6a2a9c21180d9055650bc83a80311d6a5ab40cc816f046e421c10d80170b3a42120a8d08d2d5a046c0188eb502030a54032d739210e01940808aa728820aac10d980b20964214279835682035ce4843843f0122422c155904b0e5e040427e84f321125a84842408d811a054208dc3df023505461ef8039211a1a0c5d688e708fe5a8c27588730a460fa47d897a10a024d2c843405d824a017400596ad0cf214047f08e3d10e221b445a88e302ae0544a63907482af0e44164855d209505460a8817501f9054603281512112017400585010cf23f8463d81572d4604020abc23b199e11ca0a8c05d0016140433c8fe10a5e164c0a8908d091a04020a8c2c914da48344d9405da9e201f4a7b908d0072421c84484ff2ec65324844907f210e107c21c90751b1a23843e48151210a1bd402e850b2daa56bc6a7405da4f601720a8c4871a69046eb51852309d50406046952681fb0aac82540c58406508a03ec049297a090c16c807d1b8211b4062904b005e3b72062d4bd213a0b6403e83df1b82009409d80c506423ad2062d4f1297a05dc16c807d01fa370473d8023093211fc251802f018903f63e8908c80fb0b7403e80f3a8a62ae2075d041105640d203ed09d0092090c01183df02ee126423f84a329e211b473d8025027601f493180c5a11241fc845803910ee422493583f5210a15d4a7d903480fb040431186930d2a01f2054c5cf03b9029e12b93630789025e0ab80fc80df030cac085d301be038400387ca807b1c5caf388cd108e09641ad8613067e0bec33d82828043426c00580212d22465c75a402180165a44bfb8eb48003) (q (ReplayFast.packedGroup 6 0x290c062c715018a1c1a006c1230a8e17d40a6800d12f62804b7c88cd1192241c447812113e21c9c0b2947110460fec2b882992ce227ea006c70713ee16342fa800d024a1c1c0a689f70592053a062c0b10a8e1ee42d2957d1216095446880c50b2a17da0a7c14f05b214b425080530016381412a414f86de24fa0a6c707028a0f6c38381450162133400685472416053c0a8814d284a15cc72580c50b5209520a8c1292df2233448381210b4a287c38781652aa649020a7c0b10a8e292476f8e4b04aa1654062414d92fe26240dd85950e9a15ec45b88c91c461fb20a2c00d0246151c4bd8a0102521baa097c54704b25be44bc8a8e801b0034383412986ca22e2006c1230a8e00342ca85a904aa03144bd8a0113ea035445c40c581625a2c4c08a49148a579c9b993b1119211543a58a3e801b048c2a387b90bee233446788a3244e142428384cd07be17d41649401001a2e540628255025232f423d8345040a4a5a094d46d059a1e32006c3df0ec217d4164897b027e401c804900d0ae200740069001040227ea062c0b10baa12848ad91eb018a4022091c5470f7217d4099824f0b5a048c450400d8ad600140068bdc82470f7c383813303a604fc73d82c9200e40248068571000a007420f8ea5200251b44a0412186b6201a072c0e50d9a1efc12b83b710ca217443187ef112a23cc92884b92dfe01d433186b10d5a4eec341873f11c20a943e487190809046e071825b0d9e1bf418e9285306a097c464802b0c824aa4a3a92c6821b165c06f80e1000e04a43e5841f044102d606c80b48203030c0a940fd88c636942e4956d0392194470a40fb9c120ac43c887a102e1016ec0b8865112a4d5c349802b27521d44331805b0c82039442e884f04fe0adc0d782b9028e552425b40cd80723b7205ac52d094102ae29392f481533b0c6a286eb0c0e09ca04fc067262d026e0918f1e81270c5cb4888ef2209018e02e83e7209223bc89b405d90ea21bc41088ed00ba212c8b6841520a9017670890d4807f10bc8a1400f9d6e2802000c0011c3a173c9aa800127f608b4a4897a50b9e387423f87c326ee04fc00786c7095212cc9e2877f256a4f5c13680ab1a4213245cf86f9200a04fc7f1803f2c621dac84783211fb20aac14997491d565a446d58fbe807f04fc7f185f91fb20aacba481870abe06f43b5908f1d565a446d582931f7d003e0008dfb0f8600042e7949126ee1bac6a28ec3027e4fec115800f0d8219649ee803f29ca01741a8827d04e61efc42186cf12064aa442e83cd0bf2528202ec6eb1d861efc6a2835504d609ca01fd5530095003e082846b10a100069bb800f2e825f8409f800101ce195c3be82188003003c9bb97e12e8201743be801d00024a3c3c280cb07422422000c00f2e8200743e1860f04564ddcbf09779007e0174a858d0f05b202d4b52859b0001003e9bb809b027e018c049805d0f860334005800f1c0a500402982d92f42027c306848104525dd4946409f80ba17143be801d013d003e066809300ba02a4947800f122902a600680a90136024c01f805d26ee343cb5293d51c2a17140fd802714b2378a066c657246e005402e80cd00fa014cbb480e70136024ca0093df042a11ec37b80fb0efa0ba42089751058103ee02e87c326ee18340e8822b2aa64f22066c7c30b8a1834082865700f208a429540a980c6024c01f841f07c2002ca76810081371f0c9a6975d0f864d349bb805d0126018c23091a101361714054801d251d02a60058d0f05b20b7427497a128020b3404fc0a902b5018e049852f007e01749bb8063019a027c02980fb01fa030c57f867f001a54cc080d7690b6903f6230806326ee27a44cd89e30cfe1c5477889c681f7018c20f813f01f627a46a2867f0f1a53b480540fb80c6014c20f80c313fa2bfc03d867f251653b4783409f819a018c04987c326ee014c07d934d0abe03f4061893915ee27f457f893d157e027c0f540fd93d2266c4e389850bba278a07dc1a713a103369bb8d0f240a0b6403e809300ba0b749e29401059a056cb5180a9864e51b2049d377012603a416c950b0ad200fc3e180cb016a11848d0934d0b8a5784054823f06aa471401185b4816b4ddc2b480cb1a1e481412a82dd0219024e049826126ee04fc2b48ce301d2032c12a8603045608a4123852f00ba386c7ec80b5019a5dd49e284cd00ce554c38785190a2654d463540cd8196098412a89dd18de02a4987974a816b168480440a993ba319cb1e8c6e812700fc3e193770c1a1714066809308c24d3404d800d2eba02d2049d3770f86183405485c50b261df409f82331c36024c4418fd906864bd2066c7c30c1a4ddc2b480cd04aa04fc3be810d019503ae1618300819b1f0c30685c5007e4ddc230934d01360694bae82ad016b15a43be96d5016a5a64ba481df00a502d6074826f185a5ff4615403f8f864ddc157803f04c21184bf0934d280e37b40c68245019a02d4af040cd910259aa05ac7c3007e4d34a0391a100ba003c947403f80ba4ddc01f8005054204fc05a971d055600e4308978f019a5a8a05ad78f007e0014ba09377027e0174ad28005055e00e43088087251d00fe02e937729ea17a405a9741280e0aac029803f03a2386a05ad3770f86017405a85c52cde17a4a7a82a1121e1d8407580a91f6240343118693003a) (ReplayFast.packedGroup 6 0x40e6748e7b03520ec4081806b01ee0d940dc8b45169254645a541b986ca33a473d81a90762097403580910f5662cc09b852f07b601a41ca8307163a54c458d41a9821e2df209dc13b03d506560bf8ce9142d05fe008810e828f0fec14c8b5c824707ac73d8b8100022de40918a9d03522dfa091c123143239ec5c0800116f201ac5bf80f706ca3b7c5ab41239cf62e040008b7902ce0042087c1b9021d01a6598812303722cb40348ce9152501a60348147141101a64d28b2f02462ccc59085bb164a0e941258b3103722cb40348b2b0b86136cb728b272dba2c8a0a3c12316662c845988129ac0207aa091cb2f166226940008b2d02522c82034c06903d5043e73d8b82803700041648669008e0ba200ac01500360aec334410d821a0044035801923fa0414145836d25b602ac087804d28550436008801900d600041eb836d0a7221fc19b82351b4e5692058c0b5168207ac0588a9f0b5a0e8471341018b5a1ef423f80c31c1e043408040b183d62d0405a8b7f002201ac07b8b591dbe0d540ca83ca802307e405880b504b2048c3dc8b3f128e25245058555277e50e44668b170ff606f454a8309049205fc8b88223028e07ac45685ad067a19f408088a1002221d446941bd80060a4c50581eb2bf22cec4fb95e282472d04058c12301622a7c50d8ce703d5048e09180b181626104b454123b03e048c4f741b9816a39ec5a18b81025310340944195832a05620d8c12d06ce06968ac80191fb1048e09181ea816b26bc73d89b1016a07aa0cdc5510df902d62a389a706ca06a44c88e4b0b5202d44d4415980d609740ac853f2db1065606e914d0eb614bc039831c831f04c40f54189943a27bc2dd825482af0fbc24a84e6813b0b7c68584e4810f386c0e8805280d30e942dc85e2803304ac0348019010e04fc04e81ff0a3a15aa04ec09d010e32f400c9881081215aa04ec571010f027404382c9037a00640ab80af0959055e0cd82d905ba011c2c0920e813b021c03591fd1a1600640ab8563013a12f4a8f841c82af021c0358d0b0032027425e951f0a2902760438019046a01ac0348cd71a49021e0ca806b059201a42c981bd0a5e34f46c981b1010e1764bc981cf04261e1494780e9031e2abc4179683100a31cc42f9364810f01a40ca806b1b2634f416481bd0032027421d84ad0b0a021c2ed409d832a01ac6c98d3d23fa062416481bd0032027420c8631099502760ca806b1b260b240de80192d2a01a400c8d3d00d647f41688587081501a603491fd00d204ac16481bd0032027416e9355122a335ca1180e923ce15a409f80e902ae508c00c852f0ace1c1c28d8067272a2eaa0abc3930a5e158c0c7932b04cd0276034812b059206f400c97392846027421d8157096624542b481a50742032a0d2d735051a0ad20abc0691a16508c09582c9037a055c9c6409d80d2342ca11813f02560b240de81570ba2245404e41578966090416c8156813b01a409f812b0ad203a404e8c2f0b5a35948c6409d80325ce40d24069813a01ac034409d883e06f409582c92efe01ac0e98019197a06e448a80e90386102428b85bd0016014c1b98d3b013a476c27b91d6838701ac095856a83730064b9c8203037106f600c84352c9106ee029915d009e457a0dcc2110e0d028e15e8a888033028c00c941d027d028e00c829301461c1c09581af93ee565a0d0c30f1391028e09f8019814600640cc8023089904ee59e8b7b2c7a2dba051c06b0032342c536807d08b206bc11a80a3051a04ec16082e882770f7c01240a388b2066c00c81af046a0fd403e83df0aca0664035852f024a1c1c99f8761066e11fcbd7821308820b5c029813b156a17fc55987bd11420e1c0f289930252068200cd64903360654051828d00d647f40dc812b0e0e0414164856705164b54a3896a71a7a48b47c582e71b4a00641bd405d8dd229c402e41b9833606640518297037204540359645240a083478f8e57058a3714ad58db71b760dc448941b99db20c3403182d7062a2482051c1990336008c158806b05ae0b6c0ca80a31b0d026e32097f680c7026c76c405da1363b7402e806311a6450a02ec05d1db906be03581951b4d069e16480011ae906960118095034a5a64b4d81a72c8a0c547f241a7ad360c84ac741a5855a33da0d0cb13153e2c3c08d89be833b20f432b945100f2500465a84c5041103ceac98456812b025420f883d01e502561ef841f012906363048396831703b48ae4187ad3e2f82072c0e527510606181960682eb2fac2a981cc82e32b1c54a816981c60c72081c1c50b9a07da078c0f107ca05a40818e3a82df561cb7c416d93fe22e44fa4165863e3b3a0b1c213158a2b2442b8ac082b726844a28943113a2c4a0a9c147125500fe76e803f22b1053641e814c82a3463c218883d2249053e4ca9683133905361509698828b20f4b4c412f825615c2057c4bd015d041e231840907da3604baa84c309be138423781072c265022095c0010e0d03166a2887a801b03144c5898d001a2612062c0011cf6263a006c547001a051409584cd038604bc0628a7f0252290a062c0c5028904be90f8986825705142a387b90256053412c812f2df217ec5ca85951509053600689872a622602095c00d119a241c0a7814d130e55ec095414f801a29fc0f7812a829b051400685470252)))) (q (q (ReplayFast.packedGroup 6 0xa540cb8031259a245403a87070b025a443b0806080eb045c042819700d60064020803100e6050c2d587070b0250fc06e8761000201847c4913f28aa0d7c5dd854506390186039813d062e3d2c8868c872199007e02f801f00c20b74155864d0b820f5403a40618556018402f82af003e01d418b8325052a01dc98b806f1f9e10a47e3407780ea067c326401f80be00c403982750346007c16382dd052a012c1ee864d027a3f64193912d09f602347c4401f80be068c00f806180621e3419283270119007e13a82af00be068c030812b127e002cb4882450b621c1c00f80670149018602f81a3025614bc0b3807300c204f47ec8f89064e04cc383800701ee053c07180a702e2033a030c03106420c947f192cd0965017e03982af05560a5403b83df1b3e047ca338321062e0c94030805f008a07f4a5e865728a20d2c0378fcf1f92109c5104077a1ca0a548ea82ab055e09d4097807708fe025c16382dd29ea3734025889b018e0c2a04bc03104ea426c039890f04ee207c4398097027a4564b2382511c79025e01883250f1901de097829505560abc03a8321064a3f8c52c83590842515ca7e97bd310e1bba03ac073027a09447c4406f84ea34547194069954e0c6202dcf231cba52b2008c0111fc500f601e832720ad00f62a68fe2802b3d24248910280230c7c850400780b6001c0008e7b1685001e02d806f000e0e4c5a0810f07620eb454a8069294a07aa003c06f000e1d84087400780de016c00a806916860044058800703d6016c59f89a70a8e5be446688cb120e201409095ff162e2a541b680f4800f016c00a806f168602c40088b3f134e252403480b903d6151cb7c825f0b7e232c06e822301be03840038805007a57fc58b8a9506da056200ac06f00b6269c59f8b430f7a07ac00a80b907b62a542d681330b2d0056037801100b602c40f58547134e2cfcb7c88cd120e048458b836d002a01d439886790cfe2cd404880fb050e0a34086804b0b12060203ac05b00de07ac00880b10a8e269c59f96f9119a241c0908b1706da03d454a81671292251c08080ca80df2cf402dc12b016a016c1b181232fda21843fd816702fe01bc54d8097041e039402d816702fe01bc4d6930f1696219444a886100ea01dc0bf89ad024614bc39a96b7028e35a203bc07500ee016c0b3817f01b201bc4d6930f059202ec0d483b10a5a0a7c14981af045d02ee02d816702fe048c037894f12a220fc1b18253076e52bcb3e833b0f161c4c33e82d5102e1054a0181ea80ef016c0b3817f00de241c41f800316fa4f945b7924105ee063c8d6407580b6059c0bf812300de26b49878b4b120e20fc1b187bf06de2c7406680030e2e50dc77d807700ea2df4a8d8173042e0cc204bc05b02ce05fc091806f135a4c3c5a580b515360d8cbf688650fde2184423825316aa030c06080bd01ca02fc1b78b1d0072025c05d40bf816a016c0b3817f15362d5406180e5135a02f4060812306c624045ae894f12a201bcbf68861107e1fec05f81eb0ab60524a018de72dee207c20a40e5872a0e8c03483db0351030e02d816702fe26b4091836312022d7405a8a9b2fda21943f7886101f26154039807700ea088c06f80bf06de02ec1088cfe817f016c1b18167024607ac2ad829a8177016c0b3817f12a201bc483884706c60dbc58e82110e2e0bec77d8b7d2692546a05ac05b06c6048cbf688650fde20240b3817f04a60e8409680b5135a02ec5aa80c3266a615205dc0b500b6059c0bf836302465fb44328809032a02d405f81a900b6059c0bf81d300de062c5a585dd129e26b41b181232fda219444a87ef04a61efc07e81f116ba5c64c089855096e02ec14c40bf80b604a403740b58742016c1b181232fda21944048001016a26bc4a98955170616ec30d8b5916ee136c5af96dd01c902d6000805b025a0e841b181232fda219444a87ef10c21fec12985dd016a26c44ab8b732cea2d448fc8b61295212dc14c9251275202ee05d80bf02a502d6094805b82461efc081805b108627bc0fc800d143605fca978a1710be000446f8a1d031244f450a84db0b864eb4507405b8256016c037cb7b0162043a02dc12306ca016c05a840d1171016e081818b06ca084c09187bf076e26b44a8894f16962a6cc0b83a110c2219442e885f107e1fbc46f806f16aa016c5be913d16ea042c0838b5d2e3252a40ae80bb017e03c41984107935a041c09d410b843e0d94c0b885f11be218441f83a10f7e09c40c685d30d5a1ac433d81d903aa474c198873f290101bec0b88650fde1efc03781b3024d016e3b081031536062c5a589ad06ca048c02d821d036e12dc5ba80fd16b9016e0818a9b0742062c5a5809100b601a41d68ee50ec20d9409189ad302e2194404894f12a2084c085819b16b9042ec0b88650fde218441f885d07420edca5484b702ba02ec05f80f100ae0ca408587ca80b71d841b28123135a605c42e884f10ca22543f7880902062a6c1d0818b1696253c4a88213036a049c5aa81b916ba2444a549357053249449d4805b0d26198c33e82ff06f906e654d819b81fa06565ba961103d5049ec0b88650fde20241d087bf0186049c037418b86ca048c3df818b2c162194468819b135a1d742bb418ba7962a6a081c123032a33a473d81a930a606e41b281030cfe062a0dcc0b116f5) (ReplayFast.packedGroup 6 0x16a00fc03f083e10c401e8e69003d005e16e801180120a4c1568391007e005400b80111dca01dc18d80191d963b54768840f1da500461c8803f0022006402f918f06363d4c885911f224610bc050405f8022006401e80af072200fc6d5805b044a42a418d8f3d014242d202dc03f00be0c6c851403d807e0054540843108660c6c8844011807e007c7f383130021005e0048293055a4b3403f801507220b2c02d803d002d01fe156829300124b3404683911efe016c00c803d00fe0894005408d855a0a4c004805b00324b341c8803d00fe00547038275213609dc6d5881f10e602341fc84fd1e820284865408d8012002a03fc391114a01fcb4891c280ff5a446d590ba80b70e4401f801500fe0234053805b01420292053c03f002a0d4a03fc0151c0e0e4413a909b007e4b3402d8277103e21cc03f8dab2ba6078cb489709015901fe01f98891efe5a4202dd2cd0722005413a844680130a4c1568391007e005432b807900b6012403e94f700fe029cb24933f04060b1c1f5841f093203442288009027e1c1c98e831b08d2152426096e5156617fc21280b501523b4205ac5310a8e4692054c03f015236ac88f40a780fa029a03fc2dd00b70ab4149805b00fe029c32b8391007e09d405a813f280232f4afe93d8816b0e4401f8275032601ac058d3df2802369c68586f3046a0e32057c03f015236ac8cc40a9807e42cc18d90a6814f00fc13a953f1fce01dc21980899b56004601f8011064e3ef2008c03f002101fe32b803f00fe0224a2c8111042a554a044c07f009a4cfc1c8819300d64b34383879d23fa342c3bb80ef274e358a03fc07f01110296743831f1d15023601f8015247901fe03f805b05260ab4046803f04ea0f6415f803f214a0c7c7e040978002195c966975b06e9023601f827528e636aca94407f883e592403f8089807e00540b28ea480ff107cb2482ad007e09d41ec841f086600fcb24805b04ea342202dc05b003200fc5094077807e0054772832706363a7a02dc07927be18dc378870700020a7402b8435083e1ddc149803f2b2e059c00a82750032480c37386330cae0ab41c882c50a2212d403b805b07b101de01f801500ee060c1e8801504ca1914ab388170f92198c20188151d7e1a5475e4077807e0054751831f1d99016e322849e80af4b341c8975d2d3a4a6c257403d803200f201fc6f727be00fa02ac7f31d86351437585770d410146057929b070618141c240458766524c147403f808a21fc022805b007d01160288055008a00fc156829300ee00fc1c882752136005493e819f00fe0c9c7f786f726024a4c02b969108fe0dbc38384f502aa098400e8d2480ff3f8cbef8133026245dc084919280ef067c022805500a200fc156829307220d5400a8275240e1c1c00089f700ee0c9c02b969108fe022416380272f52198403f85e681130e443c6407781523f8a02ac05510fe00fc02a805b82820db409f405580a200fc1568293033e0222028c055008b00fc15682930722067c00c805b011a1c1c028927d0bc20b1c022832700ae1e34b484057802a01da022c391002a3b948c7805f008a3c5c6d59691003a09a2028c19f007e016c046870713ee0004a008275002a006401d852f07220ab484d829306aa0ccc1a1836d04c615c42b582770232205c9198097064e015cb48847f004e01441e393d90b5e05849f540979fc60314099813102da3b0a046c03f033e016c00c82ad0526022600a87d500be0c9c03bcfbf1fea36ac750405780ae3fd202fc015040d016e00c803f055a067c00a827509a9015e7df955b1d41015601f82ad007900fe0a0805b10fe008c02d801904ea0054158803f038204fa01fc05b04fa0ccc08a8007027e48140b3821304ea00642c8909b2b8a0dc409283bd033e0bdc00a8e0705d209dc159881d10b2017c1908edd034a00fc620805500ae0bb441c92a9044e21743838cad0ec20ea40ed81d724ee3d8c00e8f5a807f00fc76e405f84ea426c00a8e0704ee2064471881d109a3b948c78a81188208bc02a82ed106a4aa441f885d065a1cbc342936506d5016e0cf8023002a193476e8fd9064e44948c7843104ea59ccc2d8743026213ec281847f034e23bc896839b22524d2c893404593763f8a01fc433007d0106867914512263d6201ecacb002b0aac00a401f84ea00f200ac01f00e6033402d864d0642011418b8005083e022400a8117008201dc87f84ef21f901060448381022a13e200ac073019a19340208321008a0c5c536841f04ea179402f8077002a5a4202fd5c527d621fa02dc01f000a016c1ef803500e6033413a94531115016e00f809100b6007c03980cd0642001413a8295000e07bc1ac957b28ae038c966805f069a018654487bd063a0f0cb42405faaa20e0202dc2dd003e024413a890f003e00145368073019a008c84d8277103e21cc192841f052a016c441836506ce515c521805f07d25a4429a873a80bf3fd43978ff080b709d4487909b04ee2064471805f2d22016c39d405f9e323fd49ed8fbe803f532402f801f008200640cb829500c20b7466a8aa708fe0abc0428237077250fc383800100ee3e24b4888ab06420c5c5dd854521fd01de039813d06420c5c87b406180be007c0c880ff006209d403082e900d201d60208085046e0ee408982c080c30b1402f801f0082)) (q (ReplayFast.packedGroup 6 0xa7c01d801f01ae00840128355006614bc0bc829306da001c383801702663f8c0288aad058e0472019c00906aa007c010802502ce4b641498007002e00f401982c725d22ab482d40338066014400a81df0266017a01dc29f0012008400f800115ba416a012c355012a002441e905b0076035c012852f00fa0ba41598007002e0e844e1816f17d90096004883d20b600ec0ce40218012007c14f802500320084b24858a80430b7414f803f00660a4c010403f803e5924012c009004a0a7cac78025053e007c095803f00fa1c1c03c86570eee0d7410a8056807f00240b587070cae4ee43bb8771020a500424d9860804b04ac01f801f01ae0a7c1c9835505260b7402880250a5e011eae08045826605e2012c2c502ce00fc38392cd00ce0024149829f05ba00cc028802500a613fc280906e807f0024095801f01ae0a7c1c98355007e14bcae0817902663ec201fc009003e0a7c095870707260d5496c8079259a195c3bb8771280214342cc91bb08563ed201ec01f15ba005201dc001012a2b72010c1670041009614f8051058a0092019c0092799007e155803b053e00cc00c801f05ba034c383403b853e00240198019003e107c01f803d279a0a4c02884ab007500fe0048167083e00f41498044807b0b4c00f4033803e00cc06c803302ee114a019c03308a500ee074813104a900ce14f801f006633a4004836f007e421a019c01f06fe4b343e7402787460e544e0402580121ba484d804900be16cc758907120e600f481f9023026a0be402c88293171007e004801f053e009403e80190a5e0a4c1aa80330e0e0004020856b1d3a3e947dd8fb91f5a009c23f85a68067007c012807d003214bc149841f02ce158c2b282dd0e0e0db41aa829f042600ec84d80b9058e178408e8007208a00cc0238ab3156a569cb4588cf05fa489cbe840478012418c77290211fc640bc340813305d61b6c0a7938b02c500ce2ff8014803f0a7c00f802500320a4c20f8355006601440238ec30dd6351417482b3289e001a023c009083e0a4c019804680a300249018e9d1f4a3eec7dc8f131f5a07cc5a94033a8a6009400c8ab9003f002401280190a5e0a4c1aa829f003e00cc032806f279a11340ee84ad008200047868051076501be0048e9d1f4a3eec7dc8f1300e23eb2032c009053e00cc149841f008f059c022d3cd004101061718d451d8622e43754033a8a6007e0128293006600241b680250ac6007c00c829f0e0e4b3403287712c464d0c2598f31122e15ba00fc0250526007c019c36f02560ce200fc009004a059c21a8019053e480c149841f058a007c38392cd0cae1ddc6d484b500663ad2012c045004a011c2c08045004a036c16382dd053e010498e95a500c70024000804707ea416c2518ab327ba057c2ff80b5210d01060228025058e0b7414f95a523fa0102012d5a5008a01342c0829f004a011409f819301610096ad283df004a011202fc0091d123c9ca4a8f2c808b0114ad2405baf5206fa029c009212e40447da8f3520da3794adf9036807b002401e8fac8093002475c902b047252548374045853e011432b805328a254fc024836e808b195c029829f0526025c022877d2b266012022c079008a0eb4033836f013214f46844045801201148444053801201e432b92d9053e014c82d80f300025144a00953f25ea131455980b50bfd014e32b92d9053e0b7416292cd00b61dc43bb83c1042a0f2494d84af001242240298fb1075e1bfa019c009204a02043ec87dd0f921f94aae907d20f23ebc81980331e5d016e96e83b2809301e43838001037d010600480490b46416a01fc079037d00f6004853320de20c4818402f83be005a00fc0092115005e06b89970c0e2aea00ac00920b5004625384672c550026004803f00220054011803c802b0024008801f0032164400b803f002a09d416e802307ae017c0d6831722163d4c0509122803f00fc011806e8023005c004803f04ea004402580190b22007c00a8ee506423b7200fc01f04ea00fc02580150cf20ac4322802f082a205c40f88190f921f7c4718a2500820c6c18b9127195659849f34041805e09d400a86790562105440b87c9103e1f7c322881911c6289440e884d00be001c01f804b00820c84397817b0d0a440c87c8d170db60f0ca88833306d5010601f90ef21da59842f793e721e5004600880190b2209d400480150cf20ac43228017007e0b747039567103e21cc02f80411dba0c5c7658ed507cd010600480170cf209d400a82b100be004400c859105ba381cab3881b11da207c43987e7058a191402d831700824b345384041802a381c13a88d324ee433c020896f2289016e00480170cf209d400a82b10022006416e8e072ace207c4398645007e4b3402d84530cf2017c00c8591007e29647608167122a024a02fc03f002a09d420f8ec100c5016e8768a71101d00f68c78321063643d200bc2750012005401182b1002e09d401f86570096005438381052802084409f91fd09120a2a00fc03f22b20c8418b90fe802f004413a8009002a008c158803f002a1c1c9ef877704221af44094011807e3434004c293055a00fc00a80090022005c00f8ee500ee0c6c00c80db1d963b44769847f081d007e01f8275003e41148c7801901b60c6c23f910b044a447a00fc01f0112036c23f8dab2d22) (q (ReplayFast.packedGroup 6 0x2a24a2b86cf00f6294c7c08a4b125a24bc44e9683072a28da009c07b13da33b44e6400d800a002c00882d70546005c1508edd1dfe001c16183a3073a006c51c85eb1492249449386010026003200dc3a300f606842a994250349005e15081511db9004eabf81751139004609580050022004c52a801c80270044009401583de2a24abd835901c6515c7c0831c802700142b8401182560054009800500220abc0398031001602140038295002e007c015873715ba2ab431c87550036072c017401f800a004c0038d7f00220a54039800b072600cc00f801b81ae2e246ed836528ae270c1428168802f001c0088085002600141578031001606440c2806b002e00ac0348add155a01d400d401780d6084c0088185024a004c0028d7f01160a540038085055e01cc018800b07260b741628033259a592408b89152136005c09e9277007e010c1b493b31081005e0358b891bb60d941a7809f09a24b4a009c12b002600562978011052a001c039800b002a007c5dd835f02d2515200ac0052c31004e0098011000a0abc039800b004a005c00a8323009200d421694c900a9005e005801100e60abc0128295000e0e4c030801717760d7ca2a87bd01c60f0cbe1831c802f514c98b40138022052c0358011033206140c8812501160a540038085000a0abc03980310016008c0148069046e01d41dc8113002e004c1c480250076061a014c00700160e4c1628016804706640c297bf2c92016200bc013002e0144216813c802f2eec1af94550f7a154407183c30da202cc5644013834a014c01e8bbb06be5154175831c8023008c009801900160014008805f00c60fd48ca82b08023004c00c80050016005c0e08010802f001406b80070d9e002c158827d00260064968806b024a005c0158add155a23fc31c92e905ee0acc1778835107e00b46ed802906ca2f2a00bc013000a002c0039649259a0b1416e82b100d600c40b38707020a47f43b0806705163b04920805d041200a2009c0230016005c02b800527724f7c00985252b51005e095800b035614bc002803101ae001c01c813900523f6402280168053035c6ed8029057a275a01cc005025635fc00380d7001606ac2978393006600a47ec85f3008d00a606b8ddb06ca00a2015cd7f231e012c015872f0067035c5f883c313ad00be003800b000a3f64017804c80530af44e1402580a21acc09e40119712007a005c391055a002a002c02300090026b1683a307422812002ca6d00160014a0e8a6d000a0094005800905420b64161802906b255ec06a81ef04f609e4146945709ce115404380330a5e00e454498250be200440f04039800202da019c4e708a611440ab801100da04fc222805b1f3500a600482d914da001400580290a5e069409580408053002c1508edd004a114c14681ba80430a8476e918f00663d5c0279134801329b40028025001600840398039000e0a5400481ef2af6210c17482b30fd500865368005004a002c003801f01aa0d64014852f02560082014c453003a00541d08c0700f2208a004c0090051018e004816a80c300241cc405f8012162a02cc0091be5015e004958e80ab00247d64053801240a2028c00920a501360048f2880970024823404980123ed2021c009205900fe0048330807b002481b403580123ee2016c009065d00ae004905c800b009420f800b02ce00b401a852f000a159409c8213007a09ec003849728aa0d7c5dd80e32dce1b3cb7c9835063a097c464864100564aa448180590cca02043ec87e1246623a4aad835b0d0500f6004800b004a00d400281390aca14bc0168167083e0ac40038019007a1d6c982804b21361c1ca0081050dee3374143803f058e4ba41888d0f08fe00541918ab3156a3a747d682bd010500fe00c804b000a179425280c927d60aa201dc35b06ca2e1478d4035aede00940058737005a0f7c01a82a10086196c0d592d1024a0a3400383f52c8a1c1c99f9401262e1d8400097af08fe342c278945506be2eec5c7817d17721ef445085ad02362b0a01ac02500161cdc6a3804d0e0e160499f94010156342c03193d8805b059c012841f001600e409c803b0a5e15942b181a5005a00d416c828d006603ac55985ff02665a2c0b140339dba463c89a9231224a4c5404d402d801600e476e852f034a00b400c83df00fa00f416180e708fe4f7c37b8032807b0064a29804a8077002c01d803908a500ee0058039035645640128139006a0b0c04e912b08ca2acc2ff854726bd00d6005801e80670de4895915f08be43c471b90d2804b00940058039052a02441ac800728ae0e4c03982a100720244095957b01c601840f7402585ae002c383802500320b92012c707075a002c0008393004a0ac413e8007003e0d640f7957b1512008475686cf01c64aacb4240258016114c0d583df006900860f780a32af5007e004904a80170aac005401d8012421a005c01f001604bc004801f00160a7c095940e80170024012802119d203b4035801f06aa0a7c09b852f0e0e03dc29690df00165a8c846801d09d5009668e8021804204fc004829f0042007c1aa8707000215c452a80551f6900860108025003200cc04a8aca80670a7c1aa801f01ae008409582131afe001c00b8015155a0e844e1895912b62fb45f385ad0bf90096010801f004a00cc14f84d48067) (ReplayFast.packedGroup 4 0x220b0c16c82db05ae0a840058005051a0a8c001816702720004003802115ba2ab4a4692d100324c12003c00100220b5c005800304f209ec14682c305b20b6c002870700262e22000c01105420b5c00582a300020254b4d400180220a8416b800b000604e413c800704f60a8c14682c305b20b6c004800104260034007801317760d7c78d86cf28aa294cb25808f12c6258489084068027382401b84e6801f004416b80010542002c0018139000e0b0c1b283a1156e2c3ca4698b102b5003600882d7054200140a2400980220a8416b800b000604e400382c3000a0024555957f001e04ac109800d2b11003e1b28b14801b5b144d18c1b001a0e9c612896512ce17f2006cac7126624c42fe400985460532001c00b000a002452c8707000622fa004c01105460b0c16b82a1001600140068001001e3b7400b801500f600240098a38802b00044d18013004e27341ce89b8802759148f1400f801a0004008827b051a002c05b400d80220a8c16b82a10016001477f80151dba005c00680030026003c2f58a4b19e62922007c3a1195a1e5c0078a0280273bfc03d80132d0e272c0d8899480270e84656879713423adc4cf400d80220a8400580151dba0034009936d0655005677f800700220a3416b800b000a0d640f780152af6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34697 : (runProg 6 (evenMask 217) (s34697,get4 s34697 0) p34697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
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
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h84 h86 h88 h104 h106 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R (R Z7145 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z712,(R Z4918 u120 120),Z712,Z712⟩,⟨Z1787,(R (R Z5723 u96 96) u124 124),Z1787,Z1787⟩,⟨Z2492,Z6494,Z2492,Z2492⟩⟩,⟨⟨(R Z165 u20 20),Z3651,Z7268,(R Z165 u20 20)⟩,⟨Z935,(R Z5045 u124 124),Z935,Z935⟩,⟨Z1929,(R (R Z5820 u106 106) u120 120),Z1929,Z1929⟩,⟨(R Z2670 u20 20),Z6660,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z406,Z3832,Z7585,Z406⟩,⟨Z1254,(R Z5177 u106 106),Z1254,Z1254⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R u113 Z2958 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z590,(R (R Z4740 u72 72) u96 96),Z7702,Z590⟩,⟨Z1478,(R (R Z5507 u87 87) u120 120),Z1478,Z1478⟩,⟨Z2327,Z6220,Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z6999,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7177,(R u65 Z28 65)⟩,⟨(R u15 Z734 15),Z4981,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1820,(R Z5749 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2518 49),Z6528,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3708,Z7321,(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5116 u96 96),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1967,(R (R Z5851 u106 106) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2739 113),Z6738,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,Z7628,(R u65 Z452 65)⟩,⟨(R u26 Z1299 26),(R (R Z5443 u87 87) u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2230,Z6084,Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6897,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z610,(R (R Z4766 u72 72) u124 124),Z7737,Z610⟩,⟨(R u26 Z1512 26),Z5617,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2355,Z6276,Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7032,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R (R Z7220 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),(R (R Z5005 u96 96) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1858,Z5774,Z1858,Z1858⟩,⟨(R u49 Z2542 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z260,Z3745,(R (R Z7370 u40 40) u104 104),Z260⟩,⟨(R Z1075 u87 87),(R Z5142 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2022,Z5960,Z2022,Z2022⟩,⟨Z2796,Z6781,Z2796,Z2796⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4174,Z7648,(R (R Z509 u90 90) u106 106)⟩,⟨Z1369,(R (R (R Z5462 u87 87) u96 96) u124 124),Z1369,Z1369⟩,⟨Z2251,(R (R Z6142 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u63 Z3127 63),Z6928,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4848 u72 72),Z7759,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5654 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2372,Z6410,Z2372,Z2372⟩,⟨(R u63 Z3274 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7245,(R u65 Z116 65)⟩,⟨(R u79 Z791 79),Z5024,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1897,(R (R Z5799 u106 106) u120 120),Z1897,Z1897⟩,⟨(R u49 Z2596 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3793,(R (R Z7461 u40 40) u104 104),(R u15 Z305 15)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5158 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2122,Z5998,Z2122,Z2122⟩,⟨(R (R Z2883 u24 24) u40 40),Z6829,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4545 u96 96) u124 124),Z7673,(R u79 Z555 79)⟩,⟨Z1404,(R Z5487 u87 87),Z1404,Z1404⟩,⟨Z2275,Z6192,Z2275,Z2275⟩,⟨Z3177,Z6977,Z3177,Z3177⟩⟩,⟨⟨Z689,(R (R Z4874 u72 72) u124 124),Z7806,Z689⟩,⟨Z1723,(R Z5703 u124 124),Z1723,Z1723⟩,⟨(R Z2400 u106 106),Z6450,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3359,Z7118,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R (R Z7154 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z717,(R Z4954 u87 87),Z717,Z717⟩,⟨Z1796,(R (R Z5733 u96 96) u106 106),Z1796,Z1796⟩,⟨(R Z2502 u104 104),Z6504,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u84 Z177 84),Z3666,(R (R Z7274 u40 40) u104 104),(R u84 Z177 84)⟩,⟨(R u84 Z952 84),(R Z5052 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1933,(R Z5838 u106 106),Z1933,Z1933⟩,⟨(R u84 Z2689 84),Z6714,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7592,(R u1 Z415 1)⟩,⟨Z1280,Z5183,Z1280,Z1280⟩,⟨(R Z2162 u58 58),Z6056,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u122 (R (R Z3015 u90 90) u106 106) 122) u124 124),(R (R Z6867 u40 40) u104 104),(R (R u122 (R (R Z3015 u90 90) u106 106) 122) u124 124),(R (R u122 (R (R Z3015 u90 90) u106 106) 122) u124 124)⟩⟩,⟨⟨Z595,(R Z4746 u72 72),(R (R Z7712 u40 40) u104 104),Z595⟩,⟨Z1494,(R Z5598 u96 96),Z1494,Z1494⟩,⟨Z2342,Z6236,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z7011,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7183,Z35⟩,⟨(R u79 Z742 79),Z4985,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1827,(R Z5754 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2526 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,Z7330,(R u65 Z226 65)⟩,⟨(R u84 Z1012 84),(R Z5125 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1971 u104 104),(R Z5864 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,Z6743,Z2750,Z2750⟩⟩,⟨⟨Z466,Z4085,Z7635,Z466⟩,⟨(R u26 Z1309 26),(R (R Z5447 u87 87) u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2238,Z6096,Z2238,Z2238⟩,⟨(R Z3068 u124 124),Z6905,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z614,(R (R Z4804 u72 72) u87 87),Z7743,Z614⟩,⟨(R Z1524 u22 22),(R Z5622 u120 120),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2359,Z6302,Z2359,Z2359⟩,⟨(R u127 Z3261 127),Z7041,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z7228,(R u65 Z68 65)⟩,⟨(R u15 Z759 15),(R (R Z5009 u96 96) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1865 u104 104),Z5779,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2548 49),Z6584,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3758,(R (R Z7381 u40 40) u104 104),(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5146 u96 96) u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2028 u104 104),Z5970,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2800 u120 120),Z6790,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4327 u87 87) u96 96),Z7657,(R u15 Z517 15)⟩,⟨Z1383,(R Z5468 u87 87),Z1383,Z1383⟩,⟨Z2255,Z6154,Z2255,Z2255⟩,⟨(R u63 Z3138 63),Z6960,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4855 u72 72) u96 96),Z7764,(R u79 Z657 79)⟩,⟨Z1629,(R (R Z5661 u96 96) u124 124),Z1629,Z1629⟩,⟨Z2382,Z6416,Z2382,Z2382⟩,⟨Z3318,Z7098,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R (R Z7250 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5028,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1905,Z5803,Z1905,Z1905⟩,⟨(R u113 Z2621 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,(R (R Z7472 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R u86 Z1127 86),(R Z5162 u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2131 u106 106),Z6006,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),Z6836,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z567,(R Z4593 u106 106),Z7680,Z567⟩,⟨Z1413,(R (R (R Z5491 u87 87) u106 106) u120 120),Z1413,Z1413⟩,⟨(R Z2290 u106 106),Z6200,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3200 u58 58),Z6982,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z693,(R (R (R Z4887 u72 72) u106 106) u124 124),(R (R Z7821 u40 40) u104 104),Z693⟩,⟨Z1736,(R Z5711 u96 96),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6464,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7159,(R u1 Z18 1)⟩,⟨Z721,(R (R Z4959 u87 87) u106 106),Z721,Z721⟩,⟨Z1800,(R (R Z5737 u96 96) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2509 49),Z6510,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3682,Z7281,(R u84 Z187 84)⟩,⟨(R u84 Z999 84),(R Z5056 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1943,(R Z5843 u106 106),Z1943,Z1943⟩,⟨(R u49 Z2705 49),Z6721,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7602,(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),Z5189,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2204,Z6064,Z2204,Z2204⟩,⟨(R u63 Z3019 63),Z6881,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z602,(R (R Z4753 u72 72) u87 87),(R (R Z7716 u40 40) u104 104),Z602⟩,⟨Z1499,(R Z5604 u96 96),Z1499,Z1499⟩,⟨Z2347,Z6255,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,Z7192,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),(R Z4991 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1834,(R Z5758 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3725,(R (R Z7346 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u84 Z1020 84),(R Z5131 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1975,Z5890,Z1975,Z1975⟩,⟨Z2764,Z6754,Z2764,Z2764⟩⟩,⟨⟨(R u26 Z475 26),(R Z4145 u96 96),Z7639,(R u26 Z475 26)⟩,⟨(R (R u26 Z1314 26) u58 58),(R (R Z5452 u87 87) u124 124),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨(R Z3092 u58 58),Z6909,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z618,(R (R Z4812 u72 72) u87 87),(R (R Z7749 u40 40) u104 104),Z618⟩,⟨(R u86 Z1546 86),(R Z5633 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2363,Z6320,Z2363,Z2363⟩,⟨(R u63 Z3266 63),(R (R Z7046 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z7234,Z87⟩,⟨(R u15 Z763 15),(R Z5014 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1869 u104 104),(R (R Z5786 u120 120) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2570 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3762,Z7426,(R u86 Z283 86)⟩,⟨(R u86 Z1110 86),(R Z5150 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2086,Z5984,Z2086,Z2086⟩,⟨(R u63 Z2826 63),Z6813,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4355 u87 87),Z7663,(R u15 Z529 15)⟩,⟨Z1392,(R Z5472 u87 87),Z1392,Z1392⟩,⟨Z2259,Z6172,Z2259,Z2259⟩,⟨(R u127 Z3152 127),Z6967,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,(R (R Z4861 u72 72) u106 106),(R (R Z7780 u40 40) u104 104),Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5673 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2389,(R (R Z6424 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3324,Z7104,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z7254,Z139⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5036 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5810,Z1912,Z1912⟩,⟨(R u113 Z2633 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z354,Z3817,(R (R Z7571 u40 40) u104 104),Z354⟩,⟨(R Z1153 u24 24),Z5166,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2137,Z6016,Z2137,Z2137⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6843,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z579,(R Z4658 u106 106),Z7689,Z579⟩,⟨Z1447,(R (R Z5497 u87 87) u124 124),Z1447,Z1447⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6207 u40 40) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u122 Z3210 122),Z6987,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z697,Z4908,(R (R Z7827 u40 40) u104 104),Z697⟩,⟨(R Z1759 u106 106),(R (R Z5715 u96 96) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6468 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,Z7132,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7165,(R u65 Z22 65)⟩,⟨(R u15 Z727 15),(R (R Z4963 u87 87) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,(R (R Z5745 u96 96) u124 124),Z1814,Z1814⟩,⟨(R u49 Z2514 49),Z6518,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3697,Z7288,(R u1 Z199 1)⟩,⟨(R u84 Z1004 84),(R (R Z5095 u87 87) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,(R (R Z5847 u106 106) u120 120),Z1957,Z1957⟩,⟨(R u49 Z2719 49),Z6728,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R (R Z7615 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R u26 Z1291 26),(R (R Z5436 u87 87) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2218,(R (R Z6074 u40 40) u104 104),Z2218,Z2218⟩,⟨(R u63 Z3030 63),Z6891,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z606,(R Z4759 u72 72),Z7724,Z606⟩,⟨Z1504,Z5608,Z1504,Z1504⟩,⟨Z2351,(R (R Z6266 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z7025,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z7200,(R u1 Z43 1)⟩,⟨(R u79 Z750 79),Z5001,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,(R Z5769 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2537 113),Z6559,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3735,(R (R Z7355 u40 40) u104 104),Z247⟩,⟨(R Z1048 u22 22),Z5137,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2002 u40 40),Z5934,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2778 u22 22),Z6760,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z496,(R Z4161 u106 106),Z7644,Z496⟩,⟨Z1356,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1356,Z1356⟩,⟨Z2247,Z6128,Z2247,Z2247⟩,⟨Z3096,Z6915,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4838 u72 72) u96 96),Z7754,(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5641 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2367,Z6402,Z2367,Z2367⟩,⟨(R u63 Z3270 63),Z7050,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,Z7239,(R u1 Z91 1)⟩,⟨(R u15 Z767 15),(R Z5019 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1892,(R Z5794 u124 124),Z1892,Z1892⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6616,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u86 Z293 86),Z3767,Z7444,(R u86 Z293 86)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5154 u120 120),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨Z2860,Z6819,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z544 79),(R Z4513 u96 96),(R (R Z7668 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R u26 Z1397 26),(R (R Z5479 u87 87) u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2263,Z6184,Z2263,Z2263⟩,⟨(R u127 Z3163 127),Z6972,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z680,(R Z4868 u72 72),(R (R Z7798 u40 40) u104 104),Z680⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5690 u106 106) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2396 u106 106),Z6434,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3351,(R (R Z7111 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z154,Z3644,Z7261,Z154⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z5040 u106 106) u124 124),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1920,(R (R Z5814 u120 120) u124 124),Z1920,Z1920⟩,⟨Z2647,(R (R Z6648 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3828,Z7579,(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1236 26),(R Z5173 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2143,Z6030,Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z583,Z4694,Z7693,Z583⟩,⟨Z1466,(R (R Z5503 u87 87) u120 120),Z1466,Z1466⟩,⟨Z2317,Z6212,Z2317,Z2317⟩,⟨(R u122 Z3220 122),(R (R Z6994 u40 40) u104 104),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z706,Z4912,Z7844,Z706⟩,⟨(R Z1763 u106 106),(R Z5719 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2476 u40 40),Z6478,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3432,(R (R Z7138 u40 40) u104 104),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z7150,(R u1 Z4 1)⟩,⟨Z714,(R Z4919 u124 124),Z714,Z714⟩,⟨Z1788,(R Z5724 u96 96),Z1788,Z1788⟩,⟨Z2493,Z6496,Z2493,Z2493⟩⟩,⟨⟨(R Z167 u20 20),Z3661,Z7270,(R Z167 u20 20)⟩,⟨(R Z940 u20 20),Z5047,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1930,(R (R Z5821 u106 106) u124 124),Z1930,Z1930⟩,⟨(R Z2671 u20 20),Z6663,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,Z7586,(R u1 Z408 1)⟩,⟨Z1273,Z5178,Z1273,Z1273⟩,⟨Z2154,Z6050,Z2154,Z2154⟩,⟨(R (R u122 (R Z3012 u106 106) 122) u124 124),(R (R Z6864 u40 40) u104 104),(R (R u122 (R Z3012 u106 106) 122) u124 124),(R (R u122 (R Z3012 u106 106) 122) u124 124)⟩⟩,⟨⟨Z591,(R Z4742 u72 72),(R (R Z7705 u40 40) u104 104),Z591⟩,⟨Z1479,(R (R Z5508 u87 87) u124 124),Z1479,Z1479⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7178,(R u65 Z29 65)⟩,⟨(R u15 Z735 15),Z4982,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R (R (R Z5750 u96 96) u120 120) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2519 49),Z6536,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3710,Z7322,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5117,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1968,Z5853,Z1968,Z1968⟩,⟨(R u113 Z2743 113),Z6739,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z455,Z3886,Z7630,Z455⟩,⟨(R u26 Z1300 26),(R Z5444 u87 87),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2235,Z6088,Z2235,Z2235⟩,⟨(R u127 Z3061 127),Z6898,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z611,(R Z4767 u72 72),Z7738,Z611⟩,⟨(R u26 Z1513 26),(R Z5618 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2356,Z6280,Z2356,Z2356⟩,⟨(R u127 Z3258 127),Z7034,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7222,(R u65 Z64 65)⟩,⟨(R u79 Z755 79),(R Z5006 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1859,Z5775,Z1859,Z1859⟩,⟨(R u49 Z2544 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z262,Z3746,Z7375,Z262⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5143 u96 96),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2024 u104 104),Z5962,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2797 86),Z6783,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4181 u124 124),Z7649,(R (R Z510 u90 90) u106 106)⟩,⟨Z1370,(R (R Z5463 u87 87) u96 96),Z1370,Z1370⟩,⟨Z2252,(R (R Z6143 u40 40) u104 104),Z2252,Z2252⟩,⟨(R u63 Z3128 63),Z6930,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4849 u72 72) u96 96),Z7760,(R u79 Z647 79)⟩,⟨Z1619,(R (R Z5656 u96 96) u106 106),Z1619,Z1619⟩,⟨Z2376,Z6411,Z2376,Z2376⟩,⟨(R u127 Z3293 127),Z7063,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7246,(R u65 Z117 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z5025,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1899,(R (R Z5800 u106 106) u124 124),Z1899,Z1899⟩,⟨(R u49 Z2597 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3794,Z7466,(R u15 Z308 15)⟩,⟨(R u86 Z1119 86),Z5159,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2125,(R (R Z6002 u40 40) u104 104),Z2125,Z2125⟩,⟨(R (R Z2884 u24 24) u40 40),Z6830,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4547 u96 96) u124 124),Z7674,(R u79 Z556 79)⟩,⟨(R u26 Z1406 26),(R (R Z5488 u87 87) u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2277,Z6194,Z2277,Z2277⟩,⟨Z3197,Z6978,Z3197,Z3197⟩⟩,⟨⟨Z690,(R (R Z4883 u72 72) u106 106),Z7810,Z690⟩,⟨Z1733,Z5704,Z1733,Z1733⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨Z3372,(R (R Z7121 u40 40) u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R (R Z7155 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z718,(R (R Z4955 u87 87) u96 96),Z718,Z718⟩,⟨Z1797,(R (R Z5734 u96 96) u106 106),Z1797,Z1797⟩,⟨Z2503,(R (R Z6506 u40 40) u104 104),Z2503,Z2503⟩⟩,⟨⟨(R u84 Z181 84),Z3668,(R (R Z7275 u40 40) u104 104),(R u84 Z181 84)⟩,⟨(R Z969 u87 87),Z5053,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1934,(R Z5839 u106 106),Z1934,Z1934⟩,⟨(R (R Z2694 u120 120) u124 124),Z6718,(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3863,Z7594,(R u1 Z420 1)⟩,⟨(R Z1282 u90 90),Z5186,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6869,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨Z599,(R Z4747 u72 72),(R (R Z7713 u40 40) u104 104),Z599⟩,⟨Z1495,(R Z5599 u96 96),Z1495,Z1495⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z7012,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7184,(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4987,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,Z5755,Z1828,Z1828⟩,⟨(R u113 Z2527 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,Z7332,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5127 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z1972 u104 104),Z5865,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2753,Z6744,Z2753,Z2753⟩⟩,⟨⟨(R u26 Z469 26),Z4087,(R (R Z7636 u40 40) u104 104),(R u26 Z469 26)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5449 u87 87),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2240,Z6102,Z2240,Z2240⟩,⟨Z3088,Z6906,Z3088,Z3088⟩⟩,⟨⟨Z615,(R (R (R Z4806 u72 72) u87 87) u106 106),Z7744,Z615⟩,⟨(R u86 Z1534 86),(R Z5623 u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2360,Z6303,Z2360,Z2360⟩,⟨(R u127 Z3263 127),Z7042,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R (R Z7231 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u15 Z760 15),(R (R Z5010 u96 96) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1866 u104 104),(R Z5780 u120 120),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2551 49),Z6588,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3759,Z7393,(R Z273 u22 22)⟩,⟨(R u86 Z1107 86),(R Z5147 u96 96),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨Z2806,Z6808,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4341 u87 87) u106 106),(R (R Z7660 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1388,(R Z5469 u87 87),Z1388,Z1388⟩,⟨Z2256,Z6156,Z2256,Z2256⟩,⟨(R u63 Z3139 63),Z6961,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4857 u72 72) u96 96) u124 124),Z7766,(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z5662 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2383,Z6418,Z2383,Z2383⟩,⟨Z3319,Z7099,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z7251,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5029 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,(R Z5805 u124 124),Z1906,Z1906⟩,⟨(R u113 Z2622 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,Z7567,(R u79 Z341 79)⟩,⟨Z1141,(R Z5163 u124 124),Z1141,Z1141⟩,⟨(R Z2133 u106 106),Z6008,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2929 49),Z6839,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z573,(R Z4594 u106 106),Z7683,Z573⟩,⟨(R Z1419 u20 20),(R (R (R Z5492 u87 87) u106 106) u124 124),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6202,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3201,Z6984,Z3201,Z3201⟩⟩,⟨⟨Z694,(R Z4894 u72 72),(R (R Z7823 u40 40) u104 104),Z694⟩,⟨Z1737,(R Z5712 u96 96),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6465 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z7129,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z7160,(R u65 Z19 65)⟩,⟨Z722,(R Z4960 u87 87),Z722,Z722⟩,⟨Z1809,(R Z5739 u96 96),Z1809,Z1809⟩,⟨(R u49 Z2510 49),Z6512,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3684,Z7283,(R Z189 u72 72)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5090 u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1944,(R (R Z5844 u106 106) u120 120),Z1944,Z1944⟩,⟨(R u49 Z2706 49),Z6722,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R (R Z7612 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5190 u120 120) u124 124),Z1287,Z1287⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨(R u63 Z3023 63),Z6884,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z603,(R Z4756 u72 72),Z7718,Z603⟩,⟨Z1500,(R (R Z5605 u96 96) u120 120),Z1500,Z1500⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7193,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4993,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1838,(R Z5759 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2531 113),Z6552,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3726,Z7348,(R u65 Z238 65)⟩,⟨Z1023,Z5134,Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z5918,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2767,Z6755,Z2767,Z2767⟩⟩,⟨⟨(R u26 Z478 26),(R Z4147 u96 96),Z7640,(R u26 Z478 26)⟩,⟨Z1341,(R Z5453 u87 87),Z1341,Z1341⟩,⟨Z2244,Z6120,Z2244,Z2244⟩,⟨(R Z3093 u58 58),(R (R Z6910 u40 40) u104 104),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4827 u72 72) u96 96),(R (R Z7750 u40 40) u104 104),(R u15 Z619 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5634 u106 106),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2364,(R (R Z6322 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3267 63),Z7047,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7235,Z88⟩,⟨(R u15 Z764 15),Z5015,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1870 u104 104),(R Z5787 u120 120),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z6604 u40 40) u104 104),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u86 Z290 86),Z3763,(R (R Z7427 u40 40) u104 104),(R u86 Z290 86)⟩,⟨(R u86 Z1111 86),Z5151,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2089,Z5986,Z2089,Z2089⟩,⟨(R u127 Z2846 127),Z6815,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4361 u87 87) u124 124),Z7664,(R u15 Z531 15)⟩,⟨Z1393,(R (R Z5474 u87 87) u106 106),Z1393,Z1393⟩,⟨Z2260,Z6174,Z2260,Z2260⟩,⟨(R u127 Z3153 127),Z6968,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R Z4864 u72 72),Z7788,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5676,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2390,Z6426,Z2390,Z2390⟩,⟨Z3325,Z7105,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7255,Z141⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5037 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R Z5811 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2634 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z364,Z3823,Z7572,Z364⟩,⟨(R Z1154 u24 24),Z5167,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2138,Z6018,Z2138,Z2138⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6844,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z580,(R (R Z4661 u106 106) u120 120),(R (R Z7690 u40 40) u104 104),Z580⟩,⟨Z1452,(R Z5498 u87 87),Z1452,Z1452⟩,⟨Z2295,(R (R Z6208 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u122 Z3214 122),Z6990,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z702,Z4909,(R (R Z7828 u40 40) u104 104),Z702⟩,⟨(R Z1760 u106 106),(R Z5716 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6472,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3413,Z7133,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7167,(R u65 Z24 65)⟩,⟨(R u15 Z728 15),(R (R Z4964 u87 87) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5746 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2515 49),Z6520,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3699,Z7290,(R u1 Z200 1)⟩,⟨(R u84 Z1005 84),(R Z5098 u87 87),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1958,(R (R Z5848 u106 106) u124 124),Z1958,Z1958⟩,⟨(R u113 Z2732 113),Z6729,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R Z7616 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u26 Z1293 26),(R Z5437 u87 87),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2223,(R (R Z6075 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u63 Z3031 63),Z6893,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z607,(R (R Z4761 u72 72) u106 106),Z7725,Z607⟩,⟨(R u26 Z1506 26),(R Z5610 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2352,(R (R Z6267 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z7027,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,Z7215,(R u1 Z44 1)⟩,⟨(R u79 Z751 79),(R Z5002 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1852,(R Z5770 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2538 113),Z6564,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z249,Z3737,Z7357,Z249⟩,⟨(R u86 Z1057 86),(R Z5138 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2015,Z5954,Z2015,Z2015⟩,⟨(R Z2779 u22 22),Z6761,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4162 u106 106),(R (R Z7645 u40 40) u104 104),(R Z506 u90 90)⟩,⟨Z1363,(R (R Z5458 u87 87) u96 96),Z1363,Z1363⟩,⟨Z2248,Z6136,Z2248,Z2248⟩,⟨(R Z3097 u58 58),Z6919,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4839 u72 72),Z7755,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5648 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2368,Z6404,Z2368,Z2368⟩,⟨(R u63 Z3271 63),Z7051,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7241 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u15 Z768 15),Z5021,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1893,(R Z5796 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2577 113),Z6622,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3769,(R (R Z7446 u40 40) u104 104),(R Z295 u72 72)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5155 u124 124),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2108,Z5992,Z2108,Z2108⟩,⟨Z2870,Z6820,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z545 79),(R Z4515 u96 96),(R (R Z7669 u40 40) u104 104),(R u79 Z545 79)⟩,⟨(R u26 Z1398 26),(R (R Z5481 u87 87) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2264,Z6186,Z2264,Z2264⟩,⟨(R u127 Z3164 127),Z6974,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z681,(R (R Z4869 u72 72) u106 106),(R (R Z7799 u40 40) u104 104),Z681⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5691 u106 106) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2397 u106 106),Z6436,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z7262,Z159⟩,⟨(R u86 (R u84 Z903 84) 86),Z5042,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1922,(R Z5815 u120 120),Z1922,Z1922⟩,⟨Z2652,Z6656,Z2652,Z2652⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3829,(R (R Z7581 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1238 26),(R Z5174 u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2145,Z6032,Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z6851,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z585,(R Z4733 u72 72),Z7694,Z585⟩,⟨Z1467,(R (R Z5504 u87 87) u124 124),Z1467,Z1467⟩,⟨Z2318,Z6214,Z2318,Z2318⟩,⟨(R u122 Z3221 122),Z6996,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z708,Z4913,Z7849,Z708⟩,⟨Z1765,(R Z5720 u96 96),Z1765,Z1765⟩,⟨Z2477,Z6480,Z2477,Z2477⟩,⟨Z3434,Z7140,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R (R Z7152 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z715,Z4920,Z715,Z715⟩,⟨Z1789,(R (R Z5730 u96 96) u124 124),Z1789,Z1789⟩,⟨Z2499,Z6498,Z2499,Z2499⟩⟩,⟨⟨(R u84 Z175 84),Z3663,(R (R Z7272 u40 40) u104 104),(R u84 Z175 84)⟩,⟨(R Z941 u20 20),(R Z5048 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z5828,Z1931,Z1931⟩,⟨(R Z2673 u20 20),Z6684,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,Z7588,(R u1 Z411 1)⟩,⟨Z1274,Z5179,Z1274,Z1274⟩,⟨(R Z2157 u58 58),Z6052,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u122 (R Z3013 u90 90) 122) u124 124),(R (R Z6865 u40 40) u104 104),(R (R u122 (R Z3013 u90 90) 122) u124 124),(R (R u122 (R Z3013 u90 90) 122) u124 124)⟩⟩,⟨⟨Z593,(R (R Z4744 u72 72) u106 106),Z7708,Z593⟩,⟨Z1480,(R Z5587 u96 96),Z1480,Z1480⟩,⟨Z2330,Z6226,Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z7006,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7179,(R u65 Z31 65)⟩,⟨(R u15 Z737 15),Z4983,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1822,(R (R Z5751 u96 96) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6539,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R (R Z7325 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R u84 Z1010 84),Z5118,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1969,(R Z5858 u124 124),Z1969,Z1969⟩,⟨(R u113 Z2744 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z459,(R Z4077 u96 96),Z7633,Z459⟩,⟨(R u26 Z1302 26),(R Z5445 u87 87),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z6899,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z612,(R (R Z4801 u72 72) u87 87),Z7739,Z612⟩,⟨Z1516,Z5619,Z1516,Z1516⟩,⟨Z2357,Z6288,Z2357,Z2357⟩,⟨(R u127 Z3259 127),Z7037,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z7224,(R u65 Z65 65)⟩,⟨(R u79 Z757 79),(R Z5007 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1860,(R Z5776 u120 120),Z1860,Z1860⟩,⟨(R u49 Z2545 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3749,(R (R Z7378 u40 40) u104 104),(R Z270 u22 22)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5144 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2025 u104 104),Z5964,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2798 86),Z6784,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4183 u124 124),Z7650,(R (R Z511 u90 90) u106 106)⟩,⟨Z1371,(R Z5464 u87 87),Z1371,Z1371⟩,⟨Z2253,(R (R Z6144 u40 40) u104 104),Z2253,Z2253⟩,⟨(R u63 Z3136 63),Z6934,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4850 u72 72) u96 96),Z7761,(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z5659 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2377,Z6412,Z2377,Z2377⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7066,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7248,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5026 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1900,(R Z5801 u106 106),Z1900,Z1900⟩,⟨(R u49 Z2598 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3795,(R (R Z7469 u40 40) u104 104),(R u15 Z309 15)⟩,⟨(R u86 Z1120 86),Z5160,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2128,(R (R Z6003 u40 40) u104 104),Z2128,Z2128⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6832 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4549 u96 96),Z7676,(R u79 Z557 79)⟩,⟨(R u26 Z1407 26),(R (R Z5489 u87 87) u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2286,Z6196,Z2286,Z2286⟩,⟨(R Z3198 u58 58),Z6979,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z691,(R (R Z4885 u72 72) u106 106),Z7813,Z691⟩,⟨Z1734,(R Z5708 u96 96),Z1734,Z1734⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6456,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,Z7123,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R (R Z7156 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z719,(R Z4957 u87 87),Z719,Z719⟩,⟨Z1798,(R (R (R Z5735 u96 96) u106 106) u120 120),Z1798,Z1798⟩,⟨(R Z2504 u104 104),(R (R Z6507 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z182,Z3670,(R (R Z7276 u40 40) u104 104),Z182⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5054 u120 120) u124 124),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1941,(R (R Z5840 u106 106) u120 120),Z1941,Z1941⟩,⟨Z2700,Z6719,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z424 1),Z3864,Z7595,(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R Z5187 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2191,Z6060,Z2191,Z2191⟩,⟨(R (R u122 (R (R Z3017 u90 90) u106 106) 122) u124 124),Z6875,(R (R u122 (R (R Z3017 u90 90) u106 106) 122) u124 124),(R (R u122 (R (R Z3017 u90 90) u106 106) 122) u124 124)⟩⟩,⟨⟨Z600,(R (R Z4749 u72 72) u124 124),(R (R Z7714 u40 40) u104 104),Z600⟩,⟨Z1496,(R Z5600 u96 96),Z1496,Z1496⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7014,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z7190,(R u1 Z37 1)⟩,⟨(R u79 Z744 79),(R Z4988 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1832,Z5756,Z1832,Z1832⟩,⟨(R u113 Z2528 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R (R Z7336 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5128,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5869 u120 120) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2755,Z6745,Z2755,Z2755⟩⟩,⟨⟨(R u26 Z471 26),(R Z4113 u124 124),Z7637,(R u26 Z471 26)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5450 u87 87),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2241,Z6104,Z2241,Z2241⟩,⟨Z3089,Z6907,Z3089,Z3089⟩⟩,⟨⟨Z616,(R (R Z4809 u72 72) u87 87),Z7746,Z616⟩,⟨(R u86 Z1535 86),Z5624,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2361,Z6308,Z2361,Z2361⟩,⟨Z3264,Z7043,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7232,(R u65 Z70 65)⟩,⟨(R u15 Z761 15),(R Z5011 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1867 u104 104),(R Z5783 u120 120),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2568 113),Z6596,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3760,Z7413,(R u86 Z281 86)⟩,⟨(R u86 Z1108 86),Z5148,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6809,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4343 u87 87) u106 106),Z7661,(R u15 Z519 15)⟩,⟨Z1389,(R (R Z5470 u87 87) u120 120),Z1389,Z1389⟩,⟨Z2257,Z6162,Z2257,Z2257⟩,⟨(R u63 Z3140 63),Z6963,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4858 u72 72) u96 96),(R (R Z7777 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),Z5663,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2384,(R (R Z6422 u40 40) u104 104),Z2384,Z2384⟩,⟨Z3320,(R (R Z7100 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z7252,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5032,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1907,Z5807,Z1907,Z1907⟩,⟨(R u113 Z2623 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3813,Z7568,(R u79 Z344 79)⟩,⟨(R Z1150 u24 24),Z5164,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),Z6012,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2930 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z574,(R Z4595 u106 106),Z7685,Z574⟩,⟨(R u84 Z1428 84),(R (R Z5493 u87 87) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6204,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u122 Z3208 122),(R (R Z6985 u40 40) u104 104),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z695,(R Z4900 u72 72),(R (R Z7824 u40 40) u104 104),Z695⟩,⟨Z1750,(R Z5713 u96 96),Z1750,Z1750⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6466 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R (R Z7130 u40 40) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z7163,(R u65 Z20 65)⟩,⟨Z723,(R Z4961 u87 87),Z723,Z723⟩,⟨Z1812,(R (R Z5741 u96 96) u124 124),Z1812,Z1812⟩,⟨(R u49 Z2511 49),Z6514,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z194,Z3686,Z7284,Z194⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5091 u87 87) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1955,(R (R Z5845 u106 106) u124 124),Z1955,Z1955⟩,⟨(R u49 Z2707 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R (R Z7613 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1289 26),(R Z5192 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2214,Z6070,Z2214,Z2214⟩,⟨(R u63 Z3024 63),Z6885,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z604,(R (R Z4757 u72 72) u96 96),Z7719,Z604⟩,⟨(R u26 Z1501 26),(R (R Z5606 u96 96) u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2349,Z6260,Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,(R (R Z7195 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z748 79),(R Z4995 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1846,(R Z5765 u120 120),Z1846,Z1846⟩,⟨(R u113 Z2533 113),Z6556,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3729,Z7351,(R u65 Z239 65)⟩,⟨Z1037,(R Z5135 u120 120),Z1037,Z1037⟩,⟨Z1977,(R (R Z5926 u40 40) u104 104),Z1977,Z1977⟩,⟨(R Z2776 u22 22),(R (R Z6757 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z481,Z4153,Z7641,Z481⟩,⟨Z1343,(R (R Z5454 u87 87) u96 96),Z1343,Z1343⟩,⟨Z2245,Z6124,Z2245,Z2245⟩,⟨(R Z3094 u58 58),Z6912,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4828 u72 72),(R (R Z7751 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1553,(R (R Z5635 u106 106) u120 120),Z1553,Z1553⟩,⟨Z2365,(R (R Z6323 u40 40) u104 104),Z2365,Z2365⟩,⟨(R u63 Z3268 63),Z7048,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z7236,(R u1 Z89 1)⟩,⟨(R u15 Z765 15),Z5017,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z5789 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2573 113),Z6608,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z291,Z3764,Z7431,Z291⟩,⟨(R u86 Z1112 86),Z5152,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2104,Z5988,Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6816,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4363 u87 87) u124 124),Z7665,(R u79 Z539 79)⟩,⟨Z1394,(R Z5477 u87 87),Z1394,Z1394⟩,⟨Z2261,Z6176,Z2261,Z2261⟩,⟨(R u127 Z3154 127),Z6969,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z676,(R (R Z4865 u72 72) u120 120),Z7794,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5678 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2394,Z6428,Z2394,Z2394⟩,⟨Z3326,Z7107,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z146,Z3641,(R (R Z7258 u40 40) u104 104),Z146⟩,⟨Z864,(R Z5038 u106 106),Z864,Z864⟩,⟨Z1918,(R Z5812 u124 124),Z1918,Z1918⟩,⟨(R u113 Z2635 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3826,Z7575,(R Z374 u24 24)⟩,⟨Z1155,Z5168,Z1155,Z1155⟩,⟨Z2140,Z6019,Z2140,Z2140⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6845,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z581,(R (R Z4663 u106 106) u120 120),Z7691,Z581⟩,⟨Z1464,(R Z5499 u87 87),Z1464,Z1464⟩,⟨Z2300,Z6210,Z2300,Z2300⟩,⟨(R u122 Z3215 122),Z6992,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z703,(R Z4910 u96 96),(R (R Z7830 u40 40) u104 104),Z703⟩,⟨Z1761,(R Z5717 u96 96),Z1761,Z1761⟩,⟨Z2454,Z6474,Z2454,Z2454⟩,⟨Z3418,Z7134,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z7168,(R u65 Z25 65)⟩,⟨(R u15 Z731 15),(R Z4965 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R (R Z5747 u96 96) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2516 49),Z6522,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3701,Z7295,(R u1 Z201 1)⟩,⟨(R u84 Z1006 84),(R (R Z5099 u87 87) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1959,(R Z5849 u106 106),Z1959,Z1959⟩,⟨(R u113 Z2733 113),Z6731,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,Z7623,(R u65 Z449 65)⟩,⟨(R u26 Z1294 26),(R Z5439 u87 87),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2224,(R (R Z6076 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z608,(R Z4764 u72 72),(R (R Z7734 u40 40) u104 104),Z608⟩,⟨(R u26 Z1507 26),(R Z5614 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2353,(R (R Z6268 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u127 Z3255 127),Z7029,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,Z7216,(R u1 Z45 1)⟩,⟨(R u79 Z752 79),(R Z5003 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1853,(R (R Z5771 u106 106) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2540 113),Z6570,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z251,Z3739,Z7360,Z251⟩,⟨(R u86 Z1058 86),(R Z5139 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2016,Z5956,Z2016,Z2016⟩,⟨Z2787,Z6764,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u106 106),(R Z4163 u106 106),Z7646,(R Z507 u106 106)⟩,⟨Z1364,(R (R Z5460 u87 87) u96 96),Z1364,Z1364⟩,⟨Z2249,Z6138,Z2249,Z2249⟩,⟨Z3124,Z6921,Z3124,Z3124⟩⟩,⟨⟨Z643,(R Z4845 u72 72),Z7756,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5650 u120 120) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2369,Z6406,Z2369,Z2369⟩,⟨(R u63 Z3272 63),Z7055,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7243,(R u1 Z104 1)⟩,⟨(R u79 Z785 79),(R Z5022 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1894,(R Z5797 u106 106),Z1894,Z1894⟩,⟨Z2594,Z6624,Z2594,Z2594⟩⟩,⟨⟨Z300,Z3773,Z7450,Z300⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5156,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2109,Z5994,Z2109,Z2109⟩,⟨(R Z2881 u24 24),(R (R Z6822 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4517 u96 96),(R (R Z7670 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1400,(R Z5484 u87 87),Z1400,Z1400⟩,⟨Z2268,Z6188,Z2268,Z2268⟩,⟨(R u127 Z3165 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z685,(R Z4871 u72 72),(R (R Z7800 u40 40) u104 104),Z685⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2398,Z6438,Z2398,Z2398⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,Z7263,(R Z162 u20 20)⟩,⟨Z917,Z5043,Z917,Z917⟩,⟨Z1923,(R Z5818 u106 106),Z1923,Z1923⟩,⟨Z2658,Z6658,Z2658,Z2658⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3830,Z7582,(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1239 26),(R (R Z5175 u106 106) u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2147,Z6034,Z2147,Z2147⟩,⟨(R u113 Z2955 113),Z6853,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z588,(R Z4738 u72 72),Z7695,Z588⟩,⟨Z1468,(R Z5505 u87 87),Z1468,Z1468⟩,⟨Z2319,Z6216,Z2319,Z2319⟩,⟨(R u122 Z3222 122),Z6997,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z709,(R Z4914 u106 106),Z709,Z709⟩,⟨Z1770,(R Z5721 u96 96),Z1770,Z1770⟩,⟨(R Z2478 u40 40),Z6482,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3437,Z7142,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R (R Z7153 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z716,(R Z4953 u87 87),Z716,Z716⟩,⟨Z1791,(R (R Z5732 u96 96) u106 106),Z1791,Z1791⟩,⟨(R Z2501 u104 104),Z6500,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z176,Z3665,(R (R Z7273 u40 40) u104 104),Z176⟩,⟨(R u84 Z951 84),(R Z5051 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1932,(R Z5833 u124 124),Z1932,Z1932⟩,⟨(R u84 Z2683 84),Z6713,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R (R Z7590 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1277,(R Z5181 u124 124),Z1277,Z1277⟩,⟨(R Z2159 u58 58),Z6054,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R u122 (R (R Z3014 u90 90) u106 106) 122) u124 124),(R (R Z6866 u40 40) u104 104),(R (R u122 (R (R Z3014 u90 90) u106 106) 122) u124 124),(R (R u122 (R (R Z3014 u90 90) u106 106) 122) u124 124)⟩⟩,⟨⟨Z594,(R Z4745 u72 72),Z7710,Z594⟩,⟨Z1490,Z5589,Z1490,Z1490⟩,⟨Z2331,Z6228,Z2331,Z2331⟩,⟨(R u63 Z3237 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R (R Z7181 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),(R Z4984 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1826,(R (R Z5752 u96 96) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2525 113),Z6540,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,Z7327,(R u65 Z225 65)⟩,⟨(R u84 Z1011 84),(R Z5120 u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1970,(R Z5863 u120 120),Z1970,Z1970⟩,⟨(R u113 Z2745 113),Z6742,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4079 u96 96),Z7634,(R u26 Z465 26)⟩,⟨(R u26 Z1305 26),(R Z5446 u87 87),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨(R u127 Z3063 127),Z6901,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z613,(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z7741 u40 40) u104 104),Z613⟩,⟨(R u26 Z1519 26),Z5621,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2358,Z6298,Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z7040,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z7227,(R u65 Z66 65)⟩,⟨Z758,(R Z5008 u96 96),Z758,Z758⟩,⟨Z1864,(R Z5777 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2547 49),Z6580,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3756,(R (R Z7380 u40 40) u104 104),(R Z271 u22 22)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5145 u96 96) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2027 u104 104),Z5968,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u86 Z2799 86),(R (R Z6786 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4325 u87 87) u96 96),(R (R Z7653 u40 40) u104 104),(R u15 Z513 15)⟩,⟨Z1382,(R (R Z5466 u87 87) u106 106),Z1382,Z1382⟩,⟨Z2254,Z6148,Z2254,Z2254⟩,⟨(R u63 Z3137 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4852 u72 72) u96 96) u106 106),Z7763,(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R (R Z5660 u96 96) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2378,Z6414,Z2378,Z2378⟩,⟨Z3317,Z7097,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7249,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5027 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,Z5802,Z1901,Z1901⟩,⟨(R u49 Z2610 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3799,(R (R Z7471 u40 40) u104 104),(R u15 Z315 15)⟩,⟨(R u86 Z1122 86),Z5161,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2130 u106 106),(R (R Z6004 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,Z6834,Z2912,Z2912⟩⟩,⟨⟨Z565,(R Z4551 u96 96),Z7678,Z565⟩,⟨(R u26 Z1410 26),(R (R Z5490 u87 87) u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6198,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3199 u58 58),Z6980,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z692,(R (R (R Z4886 u72 72) u106 106) u120 120),(R (R Z7818 u40 40) u104 104),Z692⟩,⟨Z1735,(R (R Z5710 u96 96) u106 106),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,Z7125,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7158,(R u1 Z12 1)⟩,⟨Z720,(R Z4958 u87 87),Z720,Z720⟩,⟨Z1799,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1799,Z1799⟩,⟨(R Z2505 u104 104),(R (R Z6508 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u84 Z183 84),Z3680,Z7279,(R u84 Z183 84)⟩,⟨(R u84 Z998 84),(R Z5055 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1942,(R (R Z5841 u106 106) u124 124),Z1942,Z1942⟩,⟨(R u49 Z2701 49),Z6720,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R (R Z7598 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z5188 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2203,Z6062,Z2203,Z2203⟩,⟨Z3018,Z6879,Z3018,Z3018⟩⟩,⟨⟨Z601,(R Z4750 u72 72),(R (R Z7715 u40 40) u104 104),Z601⟩,⟨Z1497,(R (R Z5601 u96 96) u106 106),Z1497,Z1497⟩,⟨Z2345,Z6252,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,Z7191,(R u1 Z38 1)⟩,⟨(R u79 Z745 79),(R Z4989 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1833,Z5757,Z1833,Z1833⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,Z7343,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5129,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1974 u104 104),Z5886,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2756,Z6746,Z2756,Z2756⟩⟩,⟨⟨Z472,(R Z4115 u124 124),Z7638,Z472⟩,⟨(R (R u26 Z1312 26) u58 58),(R (R Z5451 u87 87) u120 120),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,⟨Z3091,Z6908,Z3091,Z3091⟩⟩,⟨⟨Z617,(R (R (R Z4811 u72 72) u87 87) u124 124),(R (R Z7748 u40 40) u104 104),Z617⟩,⟨Z1536,(R Z5630 u124 124),Z1536,Z1536⟩,⟨Z2362,Z6311,Z2362,Z2362⟩,⟨(R u63 Z3265 63),Z7044,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z7233,(R u65 Z71 65)⟩,⟨(R u15 Z762 15),Z5012,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1868,(R Z5784 u124 124),Z1868,Z1868⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6602 u40 40) u104 104),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨Z282,Z3761,Z7424,Z282⟩,⟨(R u86 Z1109 86),Z5149,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2084,Z5982,Z2084,Z2084⟩,⟨(R u63 Z2815 63),(R (R Z6811 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4353 u87 87),Z7662,(R u15 Z524 15)⟩,⟨Z1390,(R (R Z5471 u87 87) u124 124),Z1390,Z1390⟩,⟨Z2258,Z6164,Z2258,Z2258⟩,⟨(R u127 Z3151 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4859 u72 72),(R (R Z7779 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5669 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2388,(R (R Z6423 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3321,Z7102,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7253,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5034 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z5809 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2632 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3816,Z7569,(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1151 u24 24),(R Z5165 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,Z6014,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6842,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z576,(R Z4654 u106 106),Z7688,Z576⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5495 u87 87),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z6206 u40 40) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u122 Z3209 122),Z6986,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z696,(R Z4906 u87 87),(R (R Z7825 u40 40) u104 104),Z696⟩,⟨Z1751,(R (R Z5714 u96 96) u120 120),Z1751,Z1751⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6467 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,Z7131,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7164,(R u65 Z21 65)⟩,⟨(R u15 Z726 15),(R Z4962 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R Z5743 u96 96),Z1813,Z1813⟩,⟨(R u49 Z2512 49),Z6516,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,Z7285,(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5092 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1956,(R Z5846 u106 106),Z1956,Z1956⟩,⟨(R u49 Z2718 49),Z6727,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R (R Z7614 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R u26 Z1290 26),(R (R Z5432 u87 87) u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2217,Z6072,Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6890,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z605,(R Z4758 u72 72),Z7723,Z605⟩,⟨Z1503,(R Z5607 u96 96),Z1503,Z1503⟩,⟨Z2350,Z6264,Z2350,Z2350⟩,⟨(R u127 Z3252 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,Z7197,(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R Z5000 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1847,(R Z5768 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2534 113),Z6558,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z244,Z3733,Z7354,Z244⟩,⟨(R Z1046 u22 22),(R Z5136 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z5927 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2777 u22 22),Z6759,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z486,Z4155,Z7643,Z486⟩,⟨Z1355,(R (R Z5455 u87 87) u96 96),Z1355,Z1355⟩,⟨Z2246,Z6126,Z2246,Z2246⟩,⟨(R Z3095 u58 58),Z6913,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4836 u72 72) u124 124),(R (R Z7752 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5636 u106 106) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2366,(R (R Z6324 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u63 Z3269 63),Z7049,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,Z7238,(R u1 Z90 1)⟩,⟨(R u15 Z766 15),(R Z5018 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1887,Z5791,Z1887,Z1887⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6612,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u86 Z292 86),Z3765,(R (R Z7437 u40 40) u104 104),(R u86 Z292 86)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z5153,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2105,Z5990,Z2105,Z2105⟩,⟨(R (R Z2855 u87 87) u120 120),Z6818,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4365 u87 87),(R (R Z7667 u40 40) u104 104),(R u79 Z543 79)⟩,⟨(R u26 Z1395 26),(R (R Z5478 u87 87) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2262,Z6182,Z2262,Z2262⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z679,(R (R Z4866 u72 72) u124 124),(R (R Z7797 u40 40) u104 104),Z679⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5687 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2395 u106 106),Z6432,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z152,Z3642,Z7260,Z152⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5039 u106 106) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1919,Z5813,Z1919,Z1919⟩,⟨(R u113 Z2636 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3827,Z7578,(R Z375 u40 40)⟩,⟨Z1235,(R Z5172 u106 106),Z1235,Z1235⟩,⟨Z2141,Z6022,Z2141,Z2141⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6846,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z582,Z4678,Z7692,Z582⟩,⟨Z1465,(R (R Z5501 u87 87) u124 124),Z1465,Z1465⟩,⟨Z2314,Z6211,Z2314,Z2314⟩,⟨(R u122 Z3216 122),Z6993,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z704,Z4911,Z7837,Z704⟩,⟨(R Z1762 u106 106),(R (R Z5718 u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2475 u40 40),Z6476,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3420,Z7135,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z7170,(R u65 Z26 65)⟩,⟨(R u15 Z732 15),(R Z4980 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R (R Z5748 u96 96) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2517 49),Z6526,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3703,(R (R Z7300 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5100 u87 87) u124 124),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1960,(R (R (R Z5850 u106 106) u120 120) u124 124),Z1960,Z1960⟩,⟨(R u113 Z2738 113),Z6735,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,Z7624,(R u65 Z450 65)⟩,⟨(R u26 Z1296 26),(R (R Z5441 u87 87) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2229,Z6080,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6896,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z609,(R (R Z4765 u72 72) u120 120),Z7736,Z609⟩,⟨Z1510,(R Z5615 u124 124),Z1510,Z1510⟩,⟨Z2354,Z6272,Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z7031,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z7217,(R u65 Z62 65)⟩,⟨(R u79 Z753 79),(R Z5004 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1854,(R (R Z5772 u106 106) u124 124),Z1854,Z1854⟩,⟨Z2541,Z6572,Z2541,Z2541⟩⟩,⟨⟨Z258,Z3742,(R (R Z7363 u40 40) u104 104),Z258⟩,⟨(R u86 Z1059 86),(R (R Z5141 u96 96) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2019,Z5958,Z2019,Z2019⟩,⟨(R u86 Z2788 86),Z6777,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4170,Z7647,(R (R Z508 u90 90) u106 106)⟩,⟨Z1366,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1366,Z1366⟩,⟨Z2250,Z6140,Z2250,Z2250⟩,⟨(R u63 Z3125 63),(R (R Z6925 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4847 u72 72) u124 124),Z7757,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5653 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2370,Z6408,Z2370,Z2370⟩,⟨(R u63 Z3273 63),Z7058,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7244,(R u65 Z115 65)⟩,⟨(R u79 Z788 79),Z5023,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1896,(R Z5798 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2595 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3774,Z7458,(R u15 Z302 15)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5157,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2121,Z5996,Z2121,Z2121⟩,⟨(R (R Z2882 u24 24) u40 40),Z6826,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4519 u96 96),(R (R Z7671 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5486 u87 87) u124 124),Z1401,Z1401⟩,⟨Z2273,Z6190,Z2273,Z2273⟩,⟨(R u127 Z3166 127),Z6976,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4872 u72 72),(R (R Z7801 u40 40) u104 104),Z688⟩,⟨Z1712,(R Z5700 u124 124),Z1712,Z1712⟩,⟨(R Z2399 u106 106),Z6442,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3649,(R (R Z7265 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z934,(R Z5044 u120 120),Z934,Z934⟩,⟨Z1924,(R Z5819 u106 106),Z1924,Z1924⟩,⟨Z2664,Z6659,Z2664,Z2664⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3831,Z7583,(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1242 26),(R (R Z5176 u106 106) u124 124),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2149,Z6036,Z2149,Z2149⟩,⟨(R u113 Z2956 113),Z6854,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z589,(R Z4739 u72 72),(R (R Z7698 u40 40) u104 104),Z589⟩,⟨Z1470,(R (R (R Z5506 u87 87) u120 120) u124 124),Z1470,Z1470⟩,⟨Z2326,Z6218,Z2326,Z2326⟩,⟨Z3227,Z6998,Z3227,Z3227⟩⟩,⟨⟨Z710,Z4917,Z710,Z710⟩,⟨Z1786,(R (R Z5722 u96 96) u120 120),Z1786,Z1786⟩,⟨(R Z2479 u40 40),Z6486,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3439,Z7143,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34697 ok34697)
