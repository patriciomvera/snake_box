import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1062930883168370708) (lf 57349)) (node (lf 1876149) (lf 8855256889685120040976) (lf 1876149) (lf 1876149)) (node (lf 59928551710733) (lf 9298239972726016966702) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 122608700391462) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740152582149) (lf 3375457) (lf 945859281344233528) (lf 24740152582149)) (node (lf 1089971177462849682) (lf 7527082313574408159256) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106587207) (lf 7527136373262611120182) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 1099000917242314812) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925139) (lf 878297595049787416) (lf 13154058308) (lf 12147925139)) (node (lf 9224227824150619963546) (lf 8855446045267516456984) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 9150666030031676768320) (lf 15101305037) (lf 15101305037)) (node (lf 139105067245757) (lf 76972793364488) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684845197) (lf 1008918479804039244) (lf 12684845197) (lf 12684845197)) (node (lf 47834058006599) (lf 1080981565829988396) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 9150666047623862812768) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 1062926485121449996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3440961) (lf 107759119400998) (lf 1597587)) (node (lf 129205167055019) (lf 9298059812248247402512) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097464516) (lf 8855274923874838855732) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753663541484) (lf 14966669354) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301739535) (lf 3260777) (lf 990902974870536248) (lf 5301739535)) (node (lf 12685058227) (lf 9150404799263056248856) (lf 12685058227) (lf 12685058227)) (node (lf 9076798001593970114710) (lf 9150593966940080570422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 122608834773062) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5838921751) (lf 95660598984739) (lf 1098987168514900038) (lf 5838921751)) (node (lf 139101174472891) (lf 1135002771930857516) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800609) (lf 9298122893429356281928) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872510601273245884) (lf 97863514603528) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 990895282853150860) (lf 6641512492847125954576) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8486466157489704943750) (lf 7896017207143898185774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 107764957872136) (lf 7181262891) (lf 7181262891)) (node (lf 3178765) (lf 7453331359479384997900) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 103365502009386) (lf 1543577607)) (node (lf 1433647) (lf 9298275985030361579536) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 8855337974269622157364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 105015306682418) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 3195253) (lf 7453367414664683094076) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 8265006119719660945432) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 9298077849736501100602) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17181909238) (lf 852063) (lf 17181909238) (lf 17181909238))) (node (node (lf 31337759285257) (lf 864790088797028387) (lf 16375513176) (lf 31337759285257)) (node (lf 1581121) (lf 1008906378532012076) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 8265105227498765598796) (lf 942147) (lf 942147)) (node (lf 2056415) (lf 13153894408) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 837748699420786704) (lf 1564833) (lf 1564833)) (node (lf 13490503876) (lf 8264979110216524578862) (lf 13490503876) (lf 13490503876)) (node (lf 68727060930605) (lf 122604942196748) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490073) (lf 9396092940) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1138699) (lf 3277139) (lf 882803389405626418) (lf 1138699)) (node (lf 131954281660560) (lf 6715398552731947221016) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482323) (lf 9150548929844295155764) (lf 16443482323) (lf 16443482323)) (node (lf 16443662517) (lf 122610311200824) (lf 16443662517) (lf 16443662517))) (node (node (lf 10403094675) (lf 3416479) (lf 134153036005436) (lf 10403094675)) (node (lf 66524816023605) (lf 8855355973274968883224) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567320846287716428) (lf 8855337980866691924032) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9298289549712696230074) (lf 129757338239064) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 963877535123947578) (lf 1099008059235991656) (lf 3959644179)) (node (lf 1728707) (lf 1116998268757737516) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 8855419053356566134862) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 134148204068872) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 9297942718657935556624) (lf 4362346513) (lf 4362346513)) (node (lf 129207314784459) (lf 8043699246124900122670) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135039063399416036) (lf 105013293023252) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309867) (lf 9932570644) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3522871) (lf 458790) (lf 548869)) (node (lf 10846928735012479320070) (lf 8855274904083629555728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59929625468941) (lf 7527091336166825705524) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040714415) (lf 1826854) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 3490145) (lf 1062952873400696888) (lf 9731940491)) (node (lf 31339638579221) (lf 8264952076524132401176) (lf 31339638579221) (lf 31339638579221)) (node (lf 103366625961301253300994070) (lf 9150449851752004452406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113038991888536552793096246) (lf 13154115652) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1253525) (lf 878307490654584856) (lf 134153572876356) (lf 1253525)) (node (lf 35738222026797) (lf 9298239960631389061144) (lf 35738222026797) (lf 35738222026797)) (node (lf 2072797) (lf 8265060189303468556360) (lf 2072797) (lf 2072797)) (node (lf 141304224719037) (lf 882786895388639240) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832378005) (lf 981902379597906006) (lf 14832378005) (lf 14832378005)) (node (lf 118211393167559) (lf 1080987063388209196) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 105012755791880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 7231925394598193938444) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 852006) (lf 1409359877)) (node (lf 128654538793098) (lf 8043708236831480463376) (lf 128654538793098) (lf 128654538793098)) (node (lf 8707854107422429315212) (lf 7527136372163099492404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986896947) (lf 105014769811498) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956875) (lf 3244397) (lf 720952) (lf 9731956875)) (node (lf 16443154611) (lf 7527109335172172431384) (lf 16443154611) (lf 16443154611)) (node (lf 66526426882121) (lf 9298276005921082507318) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 122609103208522) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429659287) (lf 109955994976291) (lf 13556842570) (lf 14429659287)) (node (lf 139101174472885) (lf 900818886352863276) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450695200) (lf 9298140907827865796680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 458760) (lf 1007735) (lf 1007735))) (node (node (lf 516129) (lf 7379382255796850196496) (lf 516129) (lf 516129)) (node (lf 40136939708425) (lf 9150395804158429397038) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 778248) (lf 15906726059) (lf 15906726059)) (node (lf 3375377) (lf 107761535320076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 129753781469226) (lf 13355835527)) (node (lf 11745452175) (lf 837753097467297816) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 8043699249423435006004) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867061) (lf 105015977410616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956877) (lf 3342709) (lf 882808888037507132) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 7527172385566955733016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 8265123232001670463546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 15839518828) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846089) (lf 1008905279020490804) (lf 15838576744) (lf 48932092846089)) (node (lf 11806492703664705601568) (lf 864793387331960876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 8855419052257054507084) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 1098987168514752520) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 927820693310373904) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 7379562416274619760686) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630956) (lf 1004413776973873164) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490079) (lf 990868890010189836) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885902347) (lf 3539287) (lf 115460666966066) (lf 2885902347)) (node (lf 32439150206995) (lf 7527055291976643887128) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443400341) (lf 9150566944242804670516) (lf 16443400341) (lf 16443400341)) (node (lf 16712114405) (lf 134153237332024) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 3539325) (lf 990895279094595644) (lf 14161207443)) (node (lf 11511308765289750364184) (lf 8855364980474223640600) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 139103322218715) (lf 7896125303430559924288) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 1099000919389798492) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1269907) (lf 918839882200645667) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 1008916274136809516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 9150666037728258162766) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 7231790286609372577804) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319057) (lf 7379508356586416799760) (lf 1319057) (lf 1319057)) (node (lf 129207314768011) (lf 8043708253324154880046) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135039063399366860) (lf 12819005460) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 129749620293670) (lf 1106053)) (node (lf 32438747504683) (lf 8265006115321614434320) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871749) (lf 9150404814656219037748) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323242088) (lf 129757338239014) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787525) (lf 3195235) (lf 13153894456) (lf 112709673787525)) (node (lf 64324987412501) (lf 6863008534118911098904) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 8855337975369133785142) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 122608700555332) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220741) (lf 981891931351760920) (lf 1062957271447437380) (lf 1220741)) (node (lf 68723570860077) (lf 837765192095219756) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 7896134315027861192776) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 1062930883167813640) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14832279693) (lf 1008926176385433690) (lf 14832279693) (lf 14832279693)) (node (lf 118210990497927) (lf 1135039055815114796) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 105014769303560) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 846753699786588172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 129749620555814) (lf 4630683653)) (node (lf 59927477723179) (lf 8855401004873196158992) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322848423038629232654) (lf 8265006135112823734324) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 105015306289202) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 3408241) (lf 16375513144) (lf 11745222795)) (node (lf 134702859460757) (lf 8855274908481676066840) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287234073) (lf 9298023806540972556346) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 14966997074) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 113254932701228) (lf 1062960569982320714) (lf 14429642887)) (node (lf 532543) (lf 1008905279020367916) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 9150666034429723279432) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 129749620293640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 8043465042451602014224) (lf 188431) (lf 188431)) (node (lf 57730333745221) (lf 8855256906177794457646) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 129757338238984) (lf 15772246187) (lf 15772246187)) (node (lf 3522835) (lf 9002893890470824935436) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 11945836594) (lf 13745036271621)) (node (lf 1433745) (lf 927825091356885016) (lf 1433745) (lf 1433745)) (node (lf 14698602707) (lf 9298077846437966217268) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 122609103093816) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675923) (lf 3424633) (lf 111063291478076) (lf 1543675923)) (node (lf 135252682399894) (lf 8265042148516679974936) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 122609640079442) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107194376) (lf 1116999922052169780) (lf 9003074072938827055186) (lf 84628054252200188107194376)) (node (lf 1153027620231151776) (lf 1080966172666970156) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 9150593979034708475980) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 851976) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 1116971880478507024) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385855918146) (lf 9150449847353957941294) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623227781164) (lf 945860934504169484) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3227943) (lf 1098955282677825548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11476770955) (lf 3359067) (lf 129754318340146) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 8264925054926368129048) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443285653) (lf 9298167918430513791028) (lf 16443285653) (lf 16443285653)) (node (lf 139104664461493) (lf 12617244732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 9003074060844199149628) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 8265105198911463276568) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810651) (lf 9150503900445091135552) (lf 1810651) (lf 1810651)) (node (lf 68726792364093) (lf 666609712007053320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 927851479636181059) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 981896874993221676) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 9298140915524447191126) (lf 2007269) (lf 2007269)) (node (lf 17249018081) (lf 8707529812508821061644) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813465) (lf 8043591143241168617488) (lf 15100813465) (lf 15100813465)) (node (lf 8634058123378647646346) (lf 8855401021365870575662) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 122605479329812) (lf 7584211023) (lf 7584211023)) (node (lf 3506479) (lf 8707754996888236507156) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1062952873400696870) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 8043681215233716191248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960629957) (lf 7527109350565335220276) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657395039200723048) (lf 1004410480452206634) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 3342691) (lf 1062957271447273528) (lf 1171471)) (node (lf 64325524299797) (lf 7600878297068635340824) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951430) (lf 9150503894947532996662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 1062972120760156228) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 1080947480969109528) (lf 8707773038774536716358) (lf 1677910023)) (node (lf 68723570810925) (lf 963865983540641836) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827035) (lf 8043744296414825070664) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131196) (lf 11408850952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990879889287708812) (lf 1135043453861691459) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127008023044231) (lf 7084360467899201519662) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 12818251784) (lf 1925227) (lf 1925227)) (node (lf 3211529) (lf 76972793724940) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3211591) (lf 134148204068902) (lf 1220741)) (node (lf 1351139265865949226) (lf 9150593946049359642640) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1071978770998051014) (lf 7527172400960118521908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 11946156082) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 3506545) (lf 1098999263142838328) (lf 13892968591)) (node (lf 31339772796967) (lf 7527136356769936703512) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438467608) (lf 9150485882748046737466) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140754200477940) (lf 1826904) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13745439023113) (lf 136347495456812) (lf 134154512400466) (lf 13745439023113)) (node (lf 1581247) (lf 837769590141796396) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 8265069198701746569292) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 103359999082504) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 9297843639466133225488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532535098123534344) (lf 7379535394676855488558) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129722712109) (lf 1004384090159480844) (lf 62129722712109) (lf 62129722712109)) (node (lf 3277077) (lf 7748542315054057996300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205138888510980100) (lf 3539279) (lf 846774592386596914) (lf 9740205138888510980100)) (node (lf 16174669969) (lf 1080947480969183256) (lf 16174669969) (lf 16174669969)) (node (lf 14698569875) (lf 9150512901047276126260) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 115461539381304) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570256915) (lf 3187075) (lf 12617187388) (lf 5570256915)) (node (lf 35737953558553) (lf 7600977376260437671960) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 7600959383852160712768) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315707) (lf 1062972121699680338) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268885140) (lf 900827140072210486) (lf 134148204068952) (lf 10268885140)) (node (lf 680003) (lf 918839882200645676) (lf 680003) (lf 680003)) (node (lf 1089999768121016514) (lf 9298276018015710412876) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067521) (lf 6980042760) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 7527055287578597376016) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 8855337970971087274030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 122604942589964) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162411) (lf 93468420816916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624500363) (lf 3244381) (lf 1062947375842787378) (lf 13624500363)) (node (lf 102816619585683) (lf 6715425574329711493144) (lf 102816619585683) (lf 102816619585683)) (node (lf 134154513055892) (lf 7084387493895012302902) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023543) (lf 1004423675799896124) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 83565836787736) (lf 8707755023276515573828) (lf 10182836929063844724740)) (node (lf 103916399648939) (lf 8265123213309972791320) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 8855401031261475225664) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672121417788) (lf 846753699786227720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 1080973869248479299) (lf 14698373275) (lf 14698373275)) (node (lf 15369609413) (lf 1135019264605519916) (lf 15369609413) (lf 15369609413)) (node (lf 7986815079) (lf 9150666042126304673878) (lf 7986815079) (lf 7986815079)) (node (lf 17248821441) (lf 882782497342275596) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 9297969740255699828752) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 8855446057362144362542) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 122606955348006) (lf 7449731119) (lf 7449731119)) (node (lf 3277107) (lf 9932963860) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 97860293378086) (lf 90117)) (node (lf 1876101) (lf 9150404794865009737744) (lf 1876101) (lf 1876101)) (node (lf 59929625468997) (lf 9298276001523035996206) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 122608834625574) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 3408225) (lf 103359999082552) (lf 42334217707533)) (node (lf 1089973376486105234) (lf 7600869289869380583448) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426915254355) (lf 7600923349557583544374) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798679) (lf 1004411581708681284) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220755) (lf 878300893584719896) (lf 120959433146436) (lf 1220755)) (node (lf 9224227823600260169882) (lf 9150593950447406153752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 9298239982621621616704) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180253) (lf 1062926485121237000) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832328845) (lf 963883583041880142) (lf 14832328845) (lf 14832328845)) (node (lf 56630687948871) (lf 1117010363385823276) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 9298240000213807661152) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 1098955282677284876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 873778601320824964) (lf 3473729) (lf 108857557303334) (lf 873778601320824964)) (node (lf 129204361715851) (lf 8855355968876922372112) (lf 129204361715851) (lf 129204361715851)) (node (lf 990904631520952460) (lf 9150422829054728552500) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1990771) (lf 945860936517435434) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 3309929) (lf 111057654333496) (lf 5301723147)) (node (lf 103915996995733) (lf 9297978751853001097240) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348809) (lf 9298167919530025418806) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440295513) (lf 1062972120894373958) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10268893331) (lf 95662008287276) (lf 1098987168515031110) (lf 10268893331)) (node (lf 12685107381) (lf 819754091852234796) (lf 12685107381) (lf 12685107381)) (node (lf 12987084341976450695256) (lf 8265123239698251857992) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056891) (lf 103358120001544) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 6715299469142098378768) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 8043591159733843034158) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 122608700391432) (lf 16040960235) (lf 16040960235)) (node (lf 3244301) (lf 103363488743436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 107763548586026) (lf 2617319431)) (node (lf 25841409253391) (lf 783709901133545496) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 9150485879449511854132) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1062954527366152242) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784716) (lf 3228021) (lf 107764756545596) (lf 1224996691971784716)) (node (lf 65424633258007) (lf 8855301930079440338968) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 9150512904345811009594) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17181909236) (lf 1826920) (lf 17181909236) (lf 17181909236))) (node (node (lf 48929945329673) (lf 900827139937992756) (lf 14764802140) (lf 48929945329673)) (node (lf 11806208975238779568160) (lf 1080963973643681836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 9150548943038434689100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 107758045659144) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 864770297587662864) (lf 1826977) (lf 1826977)) (node (lf 1646790) (lf 8855274920576303972398) (lf 1646790) (lf 1646790)) (node (lf 62129722466349) (lf 1004406080392364044) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522841) (lf 129751768203276) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1812045835) (lf 3359063) (lf 882803390479368242) (lf 1812045835)) (node (lf 1466419) (lf 6862972505321892069400) (lf 1466419) (lf 1466419)) (node (lf 14832787605) (lf 9298122882434240004148) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028069) (lf 12818645048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 3441021) (lf 103361073053756) (lf 12013707411)) (node (lf 66524279119897) (lf 9150503878454858579992) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846489067596) (lf 9150485886046581620800) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 2072701) (lf 134153237332056) (lf 2072701) (lf 2072701))) (node (node (lf 6107127827) (lf 1008913531397734458) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 1135012667535654956) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 9150566958536455831630) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 666609713215078412) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 6715425569931664982032) (lf 6509830161) (lf 6509830161)) (node (lf 120410282221707) (lf 8265060175009817395246) (lf 120410282221707) (lf 120410282221707)) (node (lf 1080994218402152652) (lf 860290892853379092) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3326251) (lf 103364025614356) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3178809) (lf 115454224302118) (lf 155655)) (node (lf 10847144907794593103878) (lf 9150422809263519252496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285601153036) (lf 7896026217641687826484) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8855513644349823500462) (lf 122609640030246) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112709673787531) (lf 3514795) (lf 1098981670956531768) (lf 112709673787531)) (node (lf 64325255864371) (lf 8855247886883911794712) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 9298023804341949300790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 14966882372) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 8707809066472044118084) (lf 10268876933)) (node (lf 68723839311931) (lf 9298275989428408090648) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353229) (lf 8855355999663247949896) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 891794094777597960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684894349) (lf 1008923977362178134) (lf 12684894349) (lf 12684894349)) (node (lf 127007486189767) (lf 1117015860944044076) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 122604941836296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293443) (lf 801717705391882252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 15838576678) (lf 4630585349)) (node (lf 128655344099466) (lf 8265069165716397735952) (lf 128655344099466) (lf 128655344099466)) (node (lf 1062970472097415308) (lf 7600923348458071916596) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8255332435) (lf 1062954526829281322) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956871) (lf 3260781) (lf 14764703800) (lf 9731956871)) (node (lf 134702322573461) (lf 7600896311467144855576) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 7379562422871689527354) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077753) (lf 1062960575552520266) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 109955995164716) (lf 129755928952906) (lf 12282159251)) (node (lf 16980123837) (lf 918833285130780716) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450662432) (lf 8855446071655795523656) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 115454224302088) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 7526956208386795044880) (lf 778273) (lf 778273)) (node (lf 57730333745223) (lf 9297969756748374245422) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 122609640030216) (lf 16040943819) (lf 16040943819)) (node (lf 3457297) (lf 7748515293456293724172) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 990885382684606506) (lf 13355901063)) (node (lf 16040452267) (lf 864774695634173976) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 8265060178308352278580) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 122608163455032) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805715085) (lf 3252619) (lf 8707746011679214305340) (lf 10805715085)) (node (lf 104465887019158) (lf 7600959361861928157208) (lf 104465887019158) (lf 104465887019158)) (node (lf 8191345281055680184474) (lf 9150566947541339553850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 16376127604) (lf 8255332411) (lf 8255332411))) (node (node (lf 84628054144109948558278664) (lf 1008913530995081268) (lf 16375513192) (lf 84628054144109948558278664)) (node (lf 11806492703664705568800) (lf 900822184887795756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876163) (lf 9150566957436944203852) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 13556596744) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 963849490866208784) (lf 1826971) (lf 1826971)) (node (lf 58829174317131) (lf 7527136368864564609070) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016382146554406048989228) (lf 12818939916) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522847) (lf 76972793987084) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033517067) (lf 3178841) (lf 11946098738) (lf 5033517067)) (node (lf 63225878437907) (lf 7600842268271616311320) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443482309) (lf 9298140896832749518900) (lf 16443482309) (lf 16443482309)) (node (lf 136905641205941) (lf 134155384815672) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 3359103) (lf 8707854098070271393852) (lf 12013756563)) (node (lf 11511308769138242404376) (lf 9150512885654113337368) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 15101305051) (lf 8043699256020504772672) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 129755190755432) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269899) (lf 918839882200670272) (lf 1269899) (lf 1269899)) (node (lf 11953940559313576148996) (lf 1080973869248479276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 9298276019115222040654) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 81373255860236) (lf 17249050849) (lf 17249050849))) (node (node (lf 1581217) (lf 7527082309176361648144) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 9150512897748741242926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 9932890132) (lf 1957999) (lf 1957999)) (node (lf 3522861) (lf 107762072190996) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 134148203675686) (lf 1138821)) (node (lf 25841543503883) (lf 9150449830861283524624) (lf 25841543503883) (lf 25841543503883)) (node (lf 112713566560397) (lf 9297978767246163886132) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323242088) (lf 134155384815654) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13758505101) (lf 3228003) (lf 107758045659192) (lf 13758505101)) (node (lf 33538930286613) (lf 7084369463003828371480) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 1004423676336767044) (lf 16577880279) (lf 16577880279))) (node (node (lf 1482901) (lf 1008889885857439768) (lf 1098986069003272260) (lf 1482901)) (node (lf 35738221977645) (lf 864786790262095916) (lf 35738221977645) (lf 35738221977645)) (node (lf 778327) (lf 8265069196502723313736) (lf 778327) (lf 778327)) (node (lf 139104664395965) (lf 3758407688) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832607381) (lf 1117012567442522202) (lf 14832607381) (lf 14832607381)) (node (lf 127007083520135) (lf 1135043453861691436) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757368004680) (lf 122606955347976) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3482023) (lf 882782497342423052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 134148203937830) (lf 10000375941)) (node (lf 59926403964941) (lf 9150548910053085855760) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879339945998) (lf 8855301945472603127860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 122607492333618) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 3441009) (lf 115455700910136) (lf 13892706443)) (node (lf 16443154581) (lf 9150422813661565763608) (lf 16443154581) (lf 16443154581)) (node (lf 66526963769369) (lf 7527172404258653405242) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 720959) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 117653516083244) (lf 14093582418) (lf 14429905047)) (node (lf 516155) (lf 1080962874132037676) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 9298239987019668127816) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 134148203675656) (lf 2105595) (lf 2105595))) (node (node (lf 516119) (lf 8264825971336519286800) (lf 516119) (lf 516119)) (node (lf 48933166948361) (lf 9150404811357684154414) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 134153237331976) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178773) (lf 7453376395475658784780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133315338245) (lf 3408207) (lf 990889780730855474) (lf 40133315338245)) (node (lf 1974447) (lf 963853888912719896) (lf 1974447) (lf 1974447)) (node (lf 16309215443) (lf 8043708256622689763380) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 1564728) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1812111379) (lf 3449251) (lf 8117477222917199183932) (lf 1812111379)) (node (lf 35737953558581) (lf 8855337958876459368472) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 9150666026733141884986) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 1004423677276291154) (lf 16980599003) (lf 16980599003))) (node (node (lf 87971199107220) (lf 1135006070465789987) (lf 1062970465587003480) (lf 87971199107220)) (node (lf 565315) (lf 1116994970222805036) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9298167931624653324364) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 15838576648) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 1134986279256424464) (lf 1564815) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 9298023799943902789678) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104396091627) (lf 1004418175020449804) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260711) (lf 9003074034455920082956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13624254603) (lf 3391835) (lf 134152364916786) (lf 13624254603)) (node (lf 102816619602099) (lf 8855220865286147522584) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259268) (lf 9150666023434607001652) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549813) (lf 14966816828) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 3473791) (lf 7453376426261984362564) (lf 1220629)) (node (lf 67624059232299) (lf 8855401009271242670104) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053766861) (lf 9298077853035035983936) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672658419804) (lf 76968364179464) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 963880284506996808) (lf 14698111123) (lf 14698111123)) (node (lf 112713432342661) (lf 1008918473160097836) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876165) (lf 8855446079352376918102) (lf 1876165) (lf 1876165)) (node (lf 17249018049) (lf 801717702841647116) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329809) (lf 8264952072126085890064) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 9150548926545760272430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 105013293416468) (lf 7584210991) (lf 7584210991)) (node (lf 3522863) (lf 111060607123476) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1098981670956531750) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 8265042144118633463824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793800333) (lf 7600896326860307644468) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200706664) (lf 1004413778987139114) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973579) (lf 3178857) (lf 13288128568) (lf 1140973579)) (node (lf 11363716799950966136882) (lf 7896026202248525037592) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999917328870719638) (lf 9298077847537477845046) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 1098986074036666436) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 1080947480969371672) (lf 13288276038) (lf 3691192343)) (node (lf 11658900734477227950124) (lf 981880382318559276) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1827031) (lf 8265105225299742343240) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 882803388063301640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853200020) (lf 1135043458626453624) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8486466157489772093634) (lf 7379508373079091216430) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255283307) (lf 14965735432) (lf 8255283307) (lf 8255283307)) (node (lf 3260681) (lf 1062926485121597452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 1099008059235991590) (lf 13221666949)) (node (lf 1351139264859291660) (lf 9298167898639304491024) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 999912930287337614) (lf 7896107282434980642868) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 14966734898) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 129749620686904) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 7600923333064909127704) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900403601495359512) (lf 9298059835337991585850) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140754200477940) (lf 14764728412) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945346069) (lf 1116988373152940067) (lf 14764703832) (lf 48929945346069)) (node (lf 1564859) (lf 864791188308672556) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 9150512914241415659596) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 103361072824328) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 783705503087034384) (lf 1319067) (lf 1319067)) (node (lf 13490503876) (lf 7527109347266800336942) (lf 13490503876) (lf 13490503876)) (node (lf 68726792478797) (lf 122604942049292) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293461) (lf 115458116829196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205143286557491204) (lf 3162451) (lf 8707709977384637136946) (lf 9740205143286557491204)) (node (lf 1581201) (lf 1116976278525018136) (lf 1581201) (lf 1581201)) (node (lf 133605092909203) (lf 9298086853637220974644) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320629) (lf 122609640030264) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570453523) (lf 3219847) (lf 120958896275516) (lf 5570453523)) (node (lf 66524816023607) (lf 7896125281440327368728) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057741) (lf 7896107289032050409536) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 10738671766) (lf 963877534855512118) (lf 1062970465587101788) (lf 10738671766)) (node (lf 1614019) (lf 927847081589604396) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 8265105228598277226574) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 129749620555784) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214797329) (lf 7895990169053459496976) (lf 2214797329) (lf 2214797329)) (node (lf 120410416455883) (lf 9150485876150976970798) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057823949) (lf 1062972117002059788) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195179) (lf 97866467393556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7453250302387237781643) (lf 3277149) (lf 882808885621522488) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 6862999526919656341528) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269451923604) (lf 8855274924974350483510) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147479) (lf 105015977771068) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022085866012676) (lf 83567380365336) (lf 111063828348996) (lf 1243022085866012676)) (node (lf 138001260109995) (lf 8855419023669752184856) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 9150548936441364922432) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 9395339272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403094669) (lf 1117002671837872200) (lf 10403094669) (lf 10403094669)) (node (lf 13758931077) (lf 1080977167783411756) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 9298276023513268551766) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 9395552268) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 352291) (lf 7084369458605781860368) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 9150593962542034059310) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 122607492284454) (lf 16175194347) (lf 16175194347)) (node (lf 3309875) (lf 129752305074196) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 11945787430) (lf 155653)) (node (lf 15302295684) (lf 9297978747454954586128) (lf 15302295684) (lf 15302295684)) (node (lf 51132458639373) (lf 7084369478396991160372) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 122609103093798) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 990895278289027128) (lf 81000834017446539126980612)) (node (lf 1089973376620322962) (lf 7896017195049270280216) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426915254343) (lf 8265006136212335362102) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 1004413780731969604) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876933) (lf 878301993096364056) (lf 13154189380) (lf 10268876933)) (node (lf 1548349) (lf 9298167903037351002136) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9298276011418640646208) (lf 16980353229) (lf 16980353229)) (node (lf 139105067180221) (lf 1098955282677071880) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805747853) (lf 1008919579315667022) (lf 10805747853) (lf 10805747853)) (node (lf 98531217785703672605851654) (lf 1080983764853276716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 9298276029010826690656) (lf 16577781959) (lf 16577781959)) (node (lf 3227907) (lf 93467883945996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3506497) (lf 720934) (lf 1089541)) (node (lf 102266259726474) (lf 9150503874056812068880) (lf 102266259726474) (lf 102266259726474)) (node (lf 1062962225558880396) (lf 9297996781644673400884) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679251) (lf 122606955724842) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 3342697) (lf 1062960569982206008) (lf 5301723143)) (node (lf 134702859460787) (lf 7084387477402337886232) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526963769431) (lf 9150666024534118629430) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 13556768842) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893319) (lf 98959536521251) (lf 13556711498) (lf 10268893319)) (node (lf 16980091067) (lf 837768490630152236) (lf 16980091067) (lf 16980091067)) (node (lf 12986944728738600517664) (lf 8855419050058031251528) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056879) (lf 107756703383560) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 6862873421732043227152) (lf 270359) (lf 270359)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846266603) (lf 122609103093768) (lf 16846266603) (lf 16846266603)) (node (lf 3293453) (lf 8707709956493916209164) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 11409227818) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 810731499300421656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 9298059832039456702516) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1062972119552196658) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784712) (lf 3277173) (lf 882808886963765308) (lf 1224996691971784712)) (node (lf 93694038668630720082395158) (lf 9150449835259330035736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825607806998102042) (lf 8043744288718243676218) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056315) (lf 15838576703) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 963877534721294388) (lf 129757136912476) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 1116992771199516716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 9298122895628379537484) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 13288128520) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 900799095143497744) (lf 1269911) (lf 1269911)) (node (lf 1646788) (lf 9150422825756193669166) (lf 1646788) (lf 1646788)) (node (lf 68726792233005) (lf 882810539720867852) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359007) (lf 134149814779916) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3424599) (lf 891810589734125618) (lf 2885787659)) (node (lf 32439284441139) (lf 7084333434206809341976) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400389) (lf 8265123228703135580212) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 129755190755384) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 3473789) (lf 1062952873400926268) (lf 14161191059)) (node (lf 66524816023577) (lf 9298077831044803428376) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305051) (lf 9298059838636526469184) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 134155384815704) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959644171) (lf 1116999922454822970) (lf 3959644171) (lf 3959644171)) (node (lf 11953940561512800755778) (lf 918844280247222316) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693637) (lf 8855446074954330406990) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 6567707499954620760076) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 6862999522521609830416) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 9150503890549486485550) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416012) (lf 882810540257738772) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3375405) (lf 846758099712180244) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 120952453529638) (lf 155659)) (node (lf 10847144912192639614982) (lf 7379562399781945344016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601103884) (lf 8264961099116549947444) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1974385) (lf 14965997606) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 3539297) (lf 891820483057057848) (lf 13758472331)) (node (lf 33538661834773) (lf 9150395792063801491480) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 7527172402059630149686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 945863686705791044) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957909) (lf 927848735823216664) (lf 990899676335767620) (lf 12147957909)) (node (lf 33539064504365) (lf 810743593928343596) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 9150503904843137646664) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 9932275720) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832377997) (lf 1117010368419266646) (lf 14832377997) (lf 14832377997)) (node (lf 113812943986823) (lf 1135030259721961516) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 105013292728328) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 801717706465624076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 16375513126) (lf 1409392645)) (node (lf 1053944579064422538) (lf 9150512881256066826256) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 7896071253637961613364) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1062972119015325738) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 3285391) (lf 852024) (lf 11745239183)) (node (lf 12685058197) (lf 8043618169236979400728) (lf 12685058197) (lf 12685058197)) (node (lf 66526426882073) (lf 7527136375461634375738) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 1099000918181838922) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 112155286667299) (lf 134153975529546) (lf 14429642899)) (node (lf 16980091061) (lf 963869282075574316) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668572) (lf 9150593976835685220424) (lf 140752589668572) (lf 140752589668572)) (node (lf 974959) (lf 120952453529608) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 7600743184681767469072) (lf 221207) (lf 221207)) (node (lf 48933166964745) (lf 7084369475098456277038) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 14965997576) (lf 16846250187) (lf 16846250187)) (node (lf 3490065) (lf 882782498684698636) (lf 3490065) (lf 3490065)))) (node (node (node (lf 108861718642823) (lf 3391821) (lf 93465468403754) (lf 108861718642823)) (node (lf 1071961176664260750) (lf 900803493190008856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469747699730) (lf 8855355988668131672116) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 112434676557187077582389300) (lf 107764957872184) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 87970662170764) (lf 3277175) (lf 891816086218522684) (lf 87970662170764)) (node (lf 135252682399922) (lf 7896107267041817853976) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956933029675162) (lf 8855446063959214129210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 16375513183) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 1080962874132037667) (lf 134156257230956) (lf 84628054252200188107210772)) (node (lf 12953559201) (lf 918836583665713196) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 9298140910026889052236) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 720904) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 981863889644126224) (lf 1237135) (lf 1237135)) (node (lf 58829979623499) (lf 7600923345159537033262) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016824881924623630434348) (lf 9396019212) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3162407) (lf 1062926485121859596) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3211609) (lf 120958225186866) (lf 9597722763)) (node (lf 92487031319406406334308386) (lf 7895990173451506008088) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14832672917) (lf 8855446060660679245876) (lf 14832672917) (lf 14832672917)) (node (lf 16712114357) (lf 882810542942093372) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 3383707) (lf 1062952873401057340) (lf 14161240211)) (node (lf 1531963) (lf 9298086838244058185752) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 8265060184905422045248) (lf 14832853197) (lf 14832853197)) (node (lf 68727329366077) (lf 134153237332072) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1532059) (lf 1116999922857476160) (lf 1532059) (lf 1532059)) (node (lf 11953940561512599404548) (lf 1117002666804314156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941733) (lf 8265123247394833252438) (lf 1941733) (lf 1941733)) (node (lf 17249050817) (lf 666609716570521612) (lf 17249050817) (lf 17249050817))) (node (node (lf 1843361) (lf 7600869285471334072336) (lf 1843361) (lf 1843361)) (node (lf 8043708269824413548682) (lf 8043744282121173909550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211051) (lf 14966489108) (lf 7584211051) (lf 7584211051)) (node (lf 3359023) (lf 882786897804951572) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 12616957990) (lf 1204357)) (node (lf 58827831894059) (lf 7600959357463881646096) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849485) (lf 7084387492795500675124) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 105014769418282) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472325) (lf 3260771) (lf 990899676335603768) (lf 13758472325)) (node (lf 64325524332597) (lf 7379517368183718068248) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164759) (lf 9298059833138968330294) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 107764958167108) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1008889885857701912) (lf 1062957271447568452) (lf 1237015)) (node (lf 68723839311925) (lf 918829986595848236) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 8855365006862502707272) (lf 778319) (lf 778319)) (node (lf 139104127525053) (lf 311304) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832607373) (lf 1117015865977405536) (lf 14832607373) (lf 14832607373)) (node (lf 127008023109831) (lf 6715425586424339398702) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 105015306240008) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3383707) (lf 9395699724) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3342661) (lf 120953259130918) (lf 1155205)) (node (lf 59927477723149) (lf 8265123208911926280208) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339913230) (lf 9150449850652492824628) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 3457393) (lf 120953259130936) (lf 11745222791)) (node (lf 1098981675319574676) (lf 9297996766251510611992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426767385) (lf 8265042167208377647162) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 1564760) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7896026202252887867526) (lf 123158389325868) (lf 120960372670546) (lf 7896026202252887867526)) (node (lf 516151) (lf 1116991671687872556) (lf 516151) (lf 516151)) (node (lf 140752589668512) (lf 9298276015816687157320) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105591) (lf 882808885621522440) (lf 2105591) (lf 2105591))) (node (node (lf 516111) (lf 8855121781696298680336) (lf 516111) (lf 516111)) (node (lf 57729259970569) (lf 9297978763947629002798) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 134155384815624) (lf 1941613) (lf 1941613)) (node (lf 3195157) (lf 8707754992490189996044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 97863514652722) (lf 40133852274697)) (node (lf 12953444497) (lf 981868287690637336) (lf 12953444497) (lf 12953444497)) (node (lf 14430134419) (lf 8265069185507607035956) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250566708) (lf 778296) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 3506553) (lf 8707773033276978577468) (lf 3422724115)) (node (lf 31339772813337) (lf 9150485864056349065240) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817037) (lf 9298276008120105762874) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 115461539561554) (lf 16980598971) (lf 16980598971))) (node (node (lf 87971199107220) (lf 1135006070465912884) (lf 1098999263142838360) (lf 87971199107220)) (node (lf 581699) (lf 1135009369000722476) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 9150666036628746534988) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 16375513096) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 6641611572038928285712) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 7600959373956556062766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057873101) (lf 122604942458892) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309863) (lf 9932423188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476787339) (lf 3490139) (lf 990889780731117618) (lf 11476787339)) (node (lf 100617462112403) (lf 9150368770466037219352) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960373522580) (lf 9298239976024551850036) (lf 120960373522580) (lf 120960373522580)) (node (lf 16443547829) (lf 945860937725395004) (lf 16443547829) (lf 16443547829))) (node (node (lf 1243006692703223812) (lf 3506559) (lf 108864805060676) (lf 1243006692703223812)) (node (lf 94905178124558541550665754) (lf 9150548914451132366872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853197) (lf 9150512907644345892928) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658419772) (lf 801717702841434120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 1008916280780783688) (lf 12550627467) (lf 12550627467)) (node (lf 15369576645) (lf 1080976068271767596) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 76969572352012) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 8855247882485865283600) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 9298122879135705120814) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 1062954525352886292) (lf 7449960527) (lf 7449960527)) (node (lf 3162419) (lf 9932832788) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 13153894438) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 8855337954478412857360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 8043618184630142189620) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194349) (lf 12819185706) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 3211625) (lf 108858631045176) (lf 1140973575)) (node (lf 93091568025198314593337364) (lf 8264961083723387158552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 9150512902146787754038) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 1099000917779185732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 13288407110) (lf 5838675991)) (node (lf 106115557187765) (lf 1008901980485435436) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827023) (lf 8855401035659521736776) (lf 1827023) (lf 1827023)) (node (lf 9445872513899808129212) (lf 891810587452260360) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282853200012) (lf 684626311150501904) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7896134315035445444742) (lf 7527082325669036064814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 105015977410568) (lf 7315742795) (lf 7315742795)) (node (lf 3293449) (lf 1098955282677432332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3293511) (lf 97867943788586) (lf 1613957)) (node (lf 11068532865973856059404) (lf 9150666003643397701648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998050958) (lf 8043681235024925491252) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 122607492595762) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 3424627) (lf 1099008059235991608) (lf 1187857)) (node (lf 65424767508519) (lf 7896071238244798824472) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 8265060181606887161914) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200477940) (lf 14967079004) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 31337759301641) (lf 1116988373153112110) (lf 852056) (lf 31337759301641)) (node (lf 1564855) (lf 900819985864507436) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 9298086866831360507980) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 1062952873400696840) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 810727101253910544) (lf 1319063) (lf 1319063)) (node (lf 13490503876) (lf 7896044228741662457902) (lf 13490503876) (lf 13490503876)) (node (lf 62129722662957) (lf 1004396184787566604) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326229) (lf 9395961868) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143287027277830) (lf 3195219) (lf 7305793456577180106802) (lf 9740205143287027277830)) (node (lf 1974465) (lf 1134990677302935576) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 8265105214304626065460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 12818513976) (lf 16980549875) (lf 16980549875))) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 12617318460) (lf 82814444134824463330082835)) (node (lf 66524279136281) (lf 8043699234030272217112) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861196) (lf 8043681241621995257920) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846250171) (lf 122610311200856) (lf 16846250171) (lf 16846250171))) (node (node (lf 10738671764) (lf 1008913531129298998) (lf 1098999263142936668) (lf 10738671764)) (node (lf 1630403) (lf 1008911876090232876) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 9150548944137946316878) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 134148203937800) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346521) (lf 8855220860888101011472) (lf 4362346521) (lf 4362346521)) (node (lf 129206509478091) (lf 9298059828740921819182) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091597) (lf 1099000914021089292) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244331) (lf 801722103438393364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155085) (lf 3293533) (lf 891816085010481208) (lf 1155085)) (node (lf 837769598330101906) (lf 7084360455804573614104) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134155184144532) (lf 9150422830154240180278) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147447) (lf 1062954528037240892) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243022086067363844) (lf 783709901133471768) (lf 7748542345840383574084) (lf 1243022086067363844)) (node (lf 7010609527555859234970) (lf 9150566928849641881624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843421) (lf 9298140903429819285568) (lf 1843421) (lf 1843421)) (node (lf 114852675792886373586534460) (lf 945832893064773640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684845205) (lf 1135017065582231587) (lf 12684845205) (lf 12684845205)) (node (lf 8412634141899923931268) (lf 1117005965339246636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 8855446081551400173658) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 76971719835660) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 7896026197850478526480) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 9298167915131978907694) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 14965735462) (lf 16175194343) (lf 16175194343)) (node (lf 3375413) (lf 134150351650836) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 103358120001574) (lf 286725)) (node (lf 56628540203047) (lf 7379535378184181071888) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 7379517383576880857140) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 1564710) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270128132100) (lf 3473761) (lf 103361072824376) (lf 9887797121270128132100)) (node (lf 1482805) (lf 8043591147639215128600) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 8855301946572114755638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 13154902084) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 878304192119652376) (lf 129755526299716) (lf 12147957909)) (node (lf 35738222026805) (lf 9150666008041444212760) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810637) (lf 7896125307828606435400) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 846758097832804360) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684894357) (lf 1117005970372755534) (lf 12684894357) (lf 12684894357)) (node (lf 98531217821732469624815622) (lf 1117012562409111596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135255904018630) (lf 9298276037806919712880) (lf 135255904018630) (lf 135255904018630)) (node (lf 3260675) (lf 6936777489418304241676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3522881) (lf 14764703782) (lf 872488965)) (node (lf 128655344124075) (lf 9298077826646756917264) (lf 128655344124075) (lf 128655344124075)) (node (lf 1062970472097464460) (lf 7379562419573154644020) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679219) (lf 1004423674591936554) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3178861) (lf 14093533240) (lf 5301985295)) (node (lf 12148170901) (lf 7379535382582227583000) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348761) (lf 9298239977124063477814) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122649) (lf 14966931530) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12282175639) (lf 98960543219756) (lf 120959835799626) (lf 12282175639)) (node (lf 12953559221) (lf 864790088797028396) (lf 12953559221) (lf 12953559221)) (node (lf 106390194929471084095537184) (lf 9150566955237920948296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 108856349229064) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 7084234350616960499728) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 8855247898978539700270) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1564680) (lf 15906726091) (lf 15906726091)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 11409358890) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 819738698689380376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026183699) (lf 7896125296833490157620) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867123) (lf 1099000916571226162) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971768328) (lf 3309941) (lf 8117450201319434911804) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 9298023787849274884120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 9298122885732774887482) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 15838576735) (lf 8389615707) (lf 8389615707))) (node (node (lf 31338296188937) (lf 1008905279020367907) (lf 134155183489116) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 1135007169977434156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 8265123241897275113548) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 108857557303304) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 918813493921415184) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9297996778346138517550) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 1004410478438940684) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473695) (lf 8707809035685718540300) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033271307) (lf 3473751) (lf 9002920932959310135346) (lf 5033271307)) (node (lf 30240126951443) (lf 7379481339386699038744) (lf 30240126951443) (lf 30240126951443)) (node (lf 14161584277) (lf 8855419039062914973748) (lf 14161584277) (lf 14161584277)) (node (lf 139104933028021) (lf 129757338239032) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 3506557) (lf 1098981670956761148) (lf 12013723795)) (node (lf 11511056563710617616408) (lf 8265069170114444247064) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709890977997) (lf 7600977398250670227520) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727732019293) (lf 1062972122370768988) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107389979) (lf 900827140743299136) (lf 6107389979) (lf 6107389979)) (node (lf 11953832472922519257092) (lf 963880277192015916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852564549) (lf 9150593980134220103758) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 666609714423037964) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319065) (lf 7084360451406527102992) (lf 1319065) (lf 1319065)) (node (lf 129206509461643) (lf 9298077843139431333934) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135037413930598604) (lf 1004410478975811604) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3391789) (lf 8707709960891962720276) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 6979780646) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7527136352371890192400) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 8855256909476329340980) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946281) (lf 122610311200806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940485) (lf 3162467) (lf 909834881834975288) (lf 9731940485)) (node (lf 64325524299827) (lf 9297969744653746339864) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038389123694614) (lf 8265042165009354391606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130775) (lf 1004418178778546244) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925125) (lf 963877532842246168) (lf 107759119564868) (lf 12147925125)) (node (lf 68723570860085) (lf 819750793317302316) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 9298077857433082495048) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 81370839941128) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12684796045) (lf 1135024766928781398) (lf 12684796045) (lf 12684796045)) (node (lf 127008023060679) (lf 1117024657037197356) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 122605478772744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326211) (lf 8707664920497642422284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 6980042790) (lf 4630618117)) (node (lf 33538124898317) (lf 8265105194513416765456) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 8043645206227906461748) (lf 43435743043599) (lf 43435743043599)) (node (lf 111830139851395719213236274) (lf 1099000916034355242) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892722831) (lf 3375473) (lf 15838576696) (lf 13892722831)) (node (lf 16443220149) (lf 8264979098121896673304) (lf 16443220149) (lf 16443220149)) (node (lf 66526963769417) (lf 9150449853951027707962) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 14093639762) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 112155286855724) (lf 8707809069770579001418) (lf 12282159239)) (node (lf 1135012671898730676) (lf 981883680853491756) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123709958095008) (lf 9298167929425630068808) (lf 123709958095008) (lf 123709958095008)) (node (lf 909407) (lf 6979780616) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 7895891089861657165840) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 129755190755336) (lf 16846250155) (lf 16846250155)) (node (lf 3522833) (lf 882782499758440460) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3490125) (lf 846774590507515954) (lf 13745036271623)) (node (lf 1581231) (lf 918817891967926296) (lf 1581231) (lf 1581231)) (node (lf 12470512453668770955282) (lf 9150503893848021368884) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 122608700391480) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1204243) (lf 3375481) (lf 891816087292264508) (lf 1204243)) (node (lf 1107989974220161174) (lf 8043681219631762702360) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029609626) (lf 9150593969139103825978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 16376389748) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210760) (lf 1080962874132160564) (lf 1098993765584666706) (lf 84628054252200188107210760)) (node (lf 17248559293) (lf 1008908577555300396) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 8855446073854818779212) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 14764703752) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 1008885487811002384) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 8265006131814288850990) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824868412175078228012) (lf 14966423564) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3211559) (lf 1098955282677694476) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403029131) (lf 3277145) (lf 11946229810) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 8043564126041450856472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482261) (lf 9150593965840568942644) (lf 16443482261) (lf 16443482261)) (node (lf 16980549861) (lf 12819333180) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 3408255) (lf 1098981670956892220) (lf 14161436819)) (node (lf 33539064487979) (lf 8043744270026546003992) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 8855355995265201438784) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 1099008066416705644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1794203) (lf 927851479636181027) (lf 1794203) (lf 1794203)) (node (lf 13758963909) (lf 1135017065582231596) (lf 13758963909) (lf 13758963909)) (node (lf 16443547845) (lf 9150566962934502342742) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 666609717644263436) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329817) (lf 7896017190651223769104) (lf 12953329817) (lf 12953329817)) (node (lf 8634004080183119200394) (lf 8265105211006091182126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211047) (lf 945860935041040404) (lf 7584211047) (lf 7584211047)) (node (lf 3408175) (lf 891794097059708948) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 103359999082534) (lf 1597573)) (node (lf 58827026554891) (lf 7896107262643771342864) (lf 58827026554891) (lf 58827026554891)) (node (lf 130305886871693) (lf 7379535397975390371892) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657395039200723052) (lf 882810541734133802) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918813498284261508) (lf 3309923) (lf 107759119401016) (lf 918813498284261508)) (node (lf 64325255864341) (lf 7527091320773662916632) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 8265060179407863906358) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1062957277017636932) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910035) (lf 1008913529116033048) (lf 1098986069003403332) (lf 1677910035)) (node (lf 68723839311917) (lf 927837185984806956) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 9298086864632337252424) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 6979633160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 846764701211852940) (lf 1135030264486920288) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 118211393151111) (lf 6862999539014284247086) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028488) (lf 122607492284424) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178761) (lf 76971719983116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 1098999263142838310) (lf 13221601413)) (node (lf 1351112876580225036) (lf 8855446040869469945872) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 131405532717255) (lf 9298023803242437673012) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1004410480989077554) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 3482023) (lf 1062970465587003448) (lf 13892706439)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 8855337977568157040698) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955258445145505848) (lf 778328) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1253401) (lf 136347495268387) (lf 14093713490) (lf 1253401)) (node (lf 516143) (lf 1135006070465789996) (lf 516143) (lf 516143)) (node (lf 843877) (lf 8043708269816829296716) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 12616957960) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 9150269686876188377104) (lf 778255) (lf 778255)) (node (lf 57730333745161) (lf 7084387489496965791790) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712141) (lf 860268902083624972) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227925) (lf 111060070252556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 103366038880306) (lf 9739988966106397196292)) (node (lf 16174817455) (lf 1008889885857513496) (lf 16174817455) (lf 16174817455)) (node (lf 16309248211) (lf 8855364995867386429492) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028083) (lf 1826872) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 3539321) (lf 115461338054716) (lf 5570207763)) (node (lf 66524279136309) (lf 9298059816646293913624) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 7527172407557188288576) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1062964973599031378) (lf 16846315739) (lf 16846315739))) (node (node (lf 87971199107220) (lf 878307492667850806) (lf 129749620686936) (lf 87971199107220)) (node (lf 614467) (lf 900825483422728236) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9298239989218691383372) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 115455700910088) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 6862972500923845558288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 8043681231726390607918) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104127639757) (lf 1004423672578670604) (lf 139104127639757) (lf 139104127639757)) (node (lf 3326247) (lf 81369766346772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11476885643) (lf 3178845) (lf 97863514914866) (lf 11476885643)) (node (lf 133602945179827) (lf 9297942723055982067736) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184259220) (lf 9298276004821570879540) (lf 134155184259220) (lf 134155184259220)) (node (lf 9298276040563618513076) (lf 103359999107132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243022086067363858) (lf 3539327) (lf 891820484265033796) (lf 1243022086067363858)) (node (lf 94905178124558541550600218) (lf 9298122867041077215256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 8265105220901695832128) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 76969572139016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 1080973869248479267) (lf 14698111115) (lf 14698111115)) (node (lf 13490495621) (lf 1117004865827602476) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 9298167937122211463254) (lf 7449944167) (lf 7449944167)) (node (lf 17248952513) (lf 846753699786440716) (lf 17248952513) (lf 17248952513))) (node (node (lf 15101075617) (lf 9150395787665754980368) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688581) (lf 9150566940944269787182) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927727) (lf 1062972117538930708) (lf 7449927727) (lf 7449927727)) (node (lf 3195187) (lf 120956211920916) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 107758045659174) (lf 1597579)) (node (lf 102816082649227) (lf 9150485859658302554128) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629901) (lf 8264979113515059462196) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248952557) (lf 11409285162) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 3228009) (lf 13556596792) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 8855256894083166552088) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1108007568553853078) (lf 8855446061760190873654) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 14966898758) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 1135014318682636312) (lf 108858631192646) (lf 3691175955)) (node (lf 12953559227) (lf 1116988373152940076) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 9150548940839411433544) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 11945787400) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282450497676) (lf 6420151563962208682000) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8486466154191170060422) (lf 7600869301964008489006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 122608163454984) (lf 7315742763) (lf 7315742763)) (node (lf 3326217) (lf 7231970430594467725324) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3375433) (lf 11408965674) (lf 1105927)) (node (lf 1351139265865949196) (lf 9298239956233342550032) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1071978770998018190) (lf 8265042163909842763828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1004423675128807474) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 3178869) (lf 7305793462074738245692) (lf 9346855575561)) (node (lf 65424767508503) (lf 8043645190834743672856) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626206978123) (lf 8855355991966666555450) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712122612) (lf 1564776) (lf 16712122612) (lf 16712122612))) (node (node (lf 48929945346057) (lf 1116999921649516590) (lf 15838576728) (lf 48929945346057)) (node (lf 1564847) (lf 918834384642424876) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 8043744298613848326220) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 891820483057057800) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 819734300642869264) (lf 1319055) (lf 1319055)) (node (lf 13490503876) (lf 8043618181331607306286) (lf 13490503876) (lf 13490503876)) (node (lf 68727060930637) (lf 1004400582834143244) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424537) (lf 120955675049996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205143287027277828) (lf 3227987) (lf 107764085456946) (lf 9740205143287027277828)) (node (lf 1974417) (lf 6641611576436974796824) (lf 1974417) (lf 1974417)) (node (lf 14832787653) (lf 8855401024664405458996) (lf 14832787653) (lf 14832787653)) (node (lf 139104664576181) (lf 14965997624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 3391869) (lf 129754989428796) (lf 10134659219)) (node (lf 35737953542169) (lf 8265060162915189489688) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567305453124927564) (lf 8265042170506912530496) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 16846119099) (lf 12818645080) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 9003074078436385194076) (lf 1269787)) (node (lf 1663171) (lf 1080969471201902636) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8265123242996786741326) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 129749620686856) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830169) (lf 9150368766067990708240) (lf 6509830169) (lf 6509830169)) (node (lf 113813212455051) (lf 7896125293534955274286) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127590605) (lf 860280997248581652) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260715) (lf 846758097833099284) (lf 3260715) (lf 3260715)))) (node (node (node (lf 24740152582155) (lf 3318163) (lf 12616958008) (lf 24740152582155)) (node (lf 1089973376620331187) (lf 7379508360984463310872) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1761367) (lf 7379562420672666271798) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 1062972120223285308) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268876947) (lf 783709902542848024) (lf 115461874925636) (lf 10268876947)) (node (lf 9224227824150620029082) (lf 9298140881439586730008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218701) (lf 9150593972437638709312) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067245805) (lf 76971719622664) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14832328853) (lf 1135017065582231619) (lf 14832328853) (lf 14832328853)) (node (lf 1630279) (lf 1008923970718318636) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 9150593986731289870426) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 76972793577484) (lf 3187075) (lf 3187075))) (node (node (lf 1482885) (lf 8264961079325340647440) (lf 1482885) (lf 1482885)) (node (lf 51132458688525) (lf 9150666020136072118318) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 122608163455014) (lf 16175194319) (lf 16175194319)) (node (lf 3391797) (lf 81370840498196) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p32412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194017877e906721fc41951f3837607140ad51f18ae219da3ddc87f0f7547be01a8204912715a438886768fbb20d43dec81b0f791b862a6854f0dc11f4619c877903ee0d423d5c7790a651a063b6871c823f078c3b0850f0be60cdc04f82ed1102221c47688b70f8a1fb447587ab116a47b412380c3018a185c30c820f0afa010c03280270b3e157410d87e10fba21fc465878b11261f440078543041a047c34081b90e62057c3628300a3db17cc19b809f048947ae3aa86c70b7e136437c861723d3237c47088b086931d5c19881e5062e0d228f3c5f30b82185a8f2c759068d478e28787610a51173e2b186ed0b9d478631380d501f209bc8efc7f50f6547761ae851d0a360e828ebc77923ad476e0a180f88feb23643fa51d9a3b217042e18d52a3b32dcc2df8b8ca3af145c0fb853482bb02bc066415982b206f40ae51d581de1172163c335058d474e3cc882ca3570cc48d551d180560da281ec1fb03fa40f28e7d101080e3ef28e6c07307d9472e0b7816b07d9472647687eca38f07040e980cca38b07bc8e1c12902b547067b488508da31b443678558a37f16ac30551bb80e60fba7dbcfb7220e46ec87d4fb79f6e0fec1fc8fc29f6f44ac2038fb6a37b3d4c1fc8f4aa37710041fc8fa8887b147405c843ca37301cc1f851b78dae115c26651b59e823d4c2038efaa36746cc88384051f8546ce20184091f5146c67df9145080e440a8d7c50f03ca46ac29491ad904a22264458888a35707941a551a98066001c01151a7824e07bc0ad51a58d9a059c17a51a380760df28cfc6650e35068632080ef0501067e0cf81bb0341229e2a188a70b9d0e1e2c08047070d1e6646d87988d871b543a746bf8d861cd435f519d8ed21c5a8ccc6eb0812173a1b2c35306c9229e45388d9111d46563758652a22f0d4c1b640538dda014a7f9c1e702ad3f661b485cf1fa320bc454c8cb11513e2637686528fb33e243ec477f84361f643bf882b06d93e3634d8133059d21064208f8991b220aa7b7c56700620db246ac63f0dbe0a0a424c0d701f5210e34d813309391f6e1ac862501ae113a3dcc8ad0f711f5e01b837c8ba31adc3e0888b11a9007e2d48559003e08aa2e6c6d30999038628b8534804b0d7c01240538ba214e42e640258b6201e41f7400781c2037c0eb400380a2014c04f80030052001c3ed80250ae6081408982871fc23f547fa86af0fae46542af8fdb05523ff23edc0250ae608140898ff8800f00ac0148025000e3fac883856d2122081414382b3054e442482f87db20391fde3fa88d9117d1f6e35591948faf15f48cf85930f9b46743e6400780563e340158029004a3fb40038f888007027c02980a1017a000c3fb443d8c1210f2390c51d0c12110238fc71f0e661c823c1c04b004500261559176800700a43eb87db109200241fa84131fe6000c8d28fd48013009404b807100e63f547f9859d0f063f62001c00900063dba3edc02b00523f447f547cf824e054a3c1c55d0012000c2be919f0f9a1f3c3bf878311361f6c42185912332170c1ea4fd1805600947e882050566442488b901c9fa315c4015910900563f4488bc55d0afa467c3e6877f1136164c3559090a043147421e4f899f12081415991169f1315c488b47d780523fe44248f888f231e443eb4849804a468a41ec7d5041321fc41e4007840a0a9c84b8025040a0a1c00380050002418c10490208fef027c02987f710913da647688ae8fef15cc0138029004a1fdc1028f691f8a0acc7b551a5a33e1f3c46d88429ed3009c7b48f7a9ef323644204f698afa467c3e6877f11363da2424c05300a200ac01387f710923de28d1c573022608128d0c2b30ae2081241bc77f106d467e00380010afa082a8cec8d911353dfe01580271f511fde3fb8f7ea33723643ec5199800e000c2cf82189fa300ac80e480f8f22203a430c80b05d11e263c488609f6315ec1c24faf8b2622763c1889c9f27164c29e864a9f1300ac8824f7f804e3dfa3fcc7890ff120e63c188389edf16741ea4f698abe164c35586a91f2d212600080070afa082c3e6877f113600ac0138029004a3da47c98f6f040a0a1c7c482b3109246527b7c55b0ae2164c424c6ab1f61211642288cb10bd1fde013802b005200940038005000221247d782871ede0acc7cc8fd104130ae4313820904de1f3c46d87f69f133da41538f88a22b236c3e74f8d8ae615b488a48499f5e3e341538f6e8f1b1e3442451978f9e236c3ed5195800e000415c82e9232208228c9c8d90f9946463e688d91015463e2be85929f5f08142b98faea31b031c8c5c887231322dc3d5518783d2023c0cc45e9825a04c401145e58bd2151c2f25185825e04ac0115183824a048c01151818da605bc266517f813e03128bec5c50106102a8bdc51907b610f20dac1b5035e1b2417b86f91913204447688dc8f2b0cc41a447938be61d84288809f03c614a444088870f2a1e4c43887ab116a130c06184010c2d2a4e8bd8c8905c60b5c5494c89a2f6322416a8ac4a2f70b8416982df154145e62018f4ea2ef038c8bac637050145ce0de81c5033945c65718d51094e350a8b7c1e7024e056a8b6c407218145ae0df81c703393d1e1d383b507623d1a8b4c73b0e6605b417f5167824e05621b3c35306cd45968b28fcd080a454a8b2c40708063f228b1c1e5068d) (ReplayFast.packedGroup 6 0x140e281852ca4f71e5411fc23f0fd2208a93cc7650f2949de44487f0a4eb1d943ca9273a35a14a2938c0a1086549be8c480c4a4db22d430c526b87b63162934c6d3099d0e062f883810869499e41388baa4cb497429547c18f822092931c1af05ed498627e8198a4bf14a492ec889117146668cc80c4a4b721443d452598bf2091a92bd1990c3149563c48830a4a71b1c2605251a3d21be290cc6f923f322b444151e7a49e47968c580c4a3c320cc3e351db82de31a28e8c78f110146360f18083231a14a28d9c78b0f8d46c68c6924ea35f06e444b519f8186185c8ccc7af117546560f38154a2c702340114fd98712127a7d8c0a101893e4e10782f6982303bc320828291ef22b437e411f8676047a47ac3531fb123ce2af8f928f2713543c942c183f20b02478c3af243123be0fe91e091db00a48ed48eb8eaa479a470c5632329237e2b1919891b70cc48d748d9a36646c227dc51709f5234e20391f8919b00ac608457f866e15fa3d5c5170f55232e19891e486db0d4c1b648b786a64742445c3551f6121fe3b3919e86970cc41a54245866e091210dc1fb043508760fd821c843307ec10c43d986ae0f6243ac1e122fd14a6287852885930cd4164420d83f20832105c1f90415091e19b824687ab0d5c1ea42c5866a0b12138c1fd04e109b60fe826c90530cc48b1434786620d1a1a2c33106890d0e198834286d30d4c1b4444d86b211321c2c355070911261ac844888970d6422544c38a22130a219c51508651ec641487b081bb20a406e48279052209a404c82910111fce41487f28fd720a43f547c390521f0a3d7c8290f5d06e644581b8909f222c42748579116215a40dc88b10e91eb644587ac8f83222c3e0400f9036003a3d3c81b0f4d1e7e40d879e8f1721fc3c5487d90fe21f23d2c87f0f4922d645b88b490ab22dc42a47e9916e1fa2317c8d30c5d21964698864915b238446f487391c221ca426c8e11099204e47088128fff23843ff47e791c21f9a448c8ed11211e3e476878e90e323b4438486391da218a428c8ed10a120464768810900323b44004689915a1a22462c8ad118921ee456887a90df22b44374819915a206243cc8cb10f11e8e46587a290db236c43647cb91b21f2a3bec8d90ef9216e46c885a8e6323cc39848bd91ee1cc244cc8ef0e61225e47a8730912b23c4398489191d61cc2344c8cd0d1118be45e862e8a8722542a1488f9122150a3e5c88f0a851f2644c85428f8f225c2a141b98f9206e23e2c7c703711ec63e581b88f1f1f140dc40dd8f620372007c78f001d1e2e3c5800e8f0f1e1c00747858f0a003a3c0c781001d1df63be800e85eb0ccc17a42f786660bda262c5110989130628884c0890f144c243448b8a26122a247c513091d12262898488891b144c24644318a2a10c221ac51508690f4e1ab83d287af0d5c1eb43d186ae0f42227c359089d149e28785268a47143c29145258a1e1492298c1e50a61173628c85cc8a6b145c29a521b8672486a8fdc51b23f5487619d921ca49f078c8f151ab8eca46aa8e5c35f239547361af91cca3ab19048ea51b986be46e27b7c3531edd49360f680e0a34b0ccc8d251bb86be46ea1c3c355070d468e1ad91a28faf0d6c3eb51b78a3246da8c0c4f72301093619f824c88831474220437d86b60df2264c51909910fce1af83f287db0d7c1f643eb86be0faa21dc51d087510e628e8438887f147421f42cd867a0b32168c33d05a10c0e19d830285fb0cec17e445d86c211721cfc35d073d128628d84a0893f146c24f449d8a361272165c33d05950b3e19e82ce87430d741d0439b86ba0e6a1cec35d07390fbe1af83ee87e30d7c1f844998a36126224dc51b09350d4619c8350a49717fc8bd44d18a321342266c5190999132e28c84ca899f1464267452f8a2e14ba296c5170a5914ce28b85329087146c4214f8d867a3e32924c14d248f22143dfc8d30f7d05560848154a48b00c41b552438fba0daa402c8d3100949062838c4ea47f05b40cb523d8ca20dac41988c6a477092403a8228a4731eec46352378ba617642ac5235816a02c4011436b86a60daa298c50f0eca149a27dc4fb0a6148ce36984f70e3514ae287852aa46317f42fd8558a45f0cf409382caa45b2214468c8d311a148ae39a873d0e2d48a61a9803101f21f741b5522786c20d6c23c52258a361a5c1c7849ea4472b14559830914b50bfe19d82fe8fc7206c3f152219fe6079c0e2819aa43f0a14011821f02ea0c02137c1fd04dd487636a82fea4371db41a852198af601142c98f6980b61fb6451879d90fe1e723c8cf690fd915fe04f8246858315fc31482c10a8608343c8889886030cec180521786761b54180521582da0672909c5b100f208aa908c7530c921bda907c57105520812906c5610b25482e30386030ab112ee24084baa41307ec032821a8a6b1dd429a50f7a412443c1d790f68eff08cc3bf5209876a0ea488f4d1b896a346a903c4ad094e12ac6964f67a40e05240a18f66a40f3e5c0a08f6ca40b31cc63491eb18ed30461da856106d529e65498a79240a30141728c10a40b0b6416e8c3494f32a4c5468a7905b629f2901c73d24031ccc36051ff9a92355c26b8d4ea3fb1d5437b51fb825212728fcc02f06d947de0dd81c502a947d631a847486db15941b6477f880e15942cf835303f6)) (q (ReplayFast.packedGroup 6 0x4d160b4816b00454d0e08d814ea68317c41e493408f8b46243e253418c2e4704219485390e6214a99fc8af0c2d4cf60f180ad013e030c3d491892392221c29487250eae091463b820f0422308c99dc16d242d4ce605081e3015a14a429584d309622a340f38109033e066c03e816d0186308c3d4821123924c7a8fbd1f7032d4cde0cd81d7230a45da99acc35015a254493c91ab0612308c90b822126614cce0b4810303350546295924702a12106420836aa6631b540b6921d22e648540f38a7905a209ec39a86990e3a177c2ac53118ec2078c98c852b249e1704988807d26194c662f9809f1102221c8e49189116a47b498c80c28f27059c3668792a65f1cd439e871ca65b48cc234819aa6571d6418b92fea537026405c929b233d4ca63b48b35015a2ea49648309184605b436a92170e3a01c42e98228a64f1da405693270bba1c7298ac76526294c9e269850b24ea0c5c63b53258d261d3a991c3c9264317e4219463b8c761d3a98fc5f904894c762e1924f11061f9c11d531b83d6485298cc2330c2d4c5e01c8204a62b0c5c1a4927526224c4e41288890a554c4605684d322e6476c26b81bb03ce31a454684a718c24c3e22884cd0e7a12728edc0ad09a6135c8ed819c89f71dac27d530d813e17cc8cf530ba4b6030a984c09f01854c1e10791eca60b1dd4299423f8b52089a056c0ad04be08fa977c7592605140e1b78420847f27dc056830525de1dd40f6823f186a0784299850309a614042758c77189e31a43ac86c7166a1714981c7950df24c06456881ea5ff078404192c6a5df27dc9778c6ea5eb041407f8022a5df078c182823f186a1d9493a927909a62094444852b25fe31dc26d84d725de313c634818b030e079c97a8a8d1886129c1b78c6108a211d297fc23f186a1d940f1830524f22094444852b10ae49d426980ad0ed22cd497f8c5901424b1c03e808325ea313c62185dd078618841bf85eb08694bfe59a80ad060a078c11f8c3524f22074408927509a61d9497f8c4f01064b241298ba8a5ff2cd41928c23015a0c1497b8c6904a61b340b38ba925f7084417b52ef847e30d43b281e3060a49e441288890a5649d426980ad12a2136c26b8c4f18d205bc973920518b20284963807d25ea310c925c36f0789481692583db016e02cc2658459004508fe12e80ad815a4bf405681ed0a5e08fc4fb92fb189e02b4639830509d648142f98251175108fe97d8c4f18e60c14977832b186a2cd40f085c3010608fc94452efa5f6313c05681ed18e60c1463b87550b7e4bbc61a81e12512207c41188ad116a185c39586f909a614ba977cc7325de31da97ec76b0a054bee05692f98a024a7e0f6852e84ab015406240ad98e60c14637876104aa0cac1928c35166a079494492751046134c45a80ad189e170c26a861718d217ac2f885f30da605bc2678c591752484c24ac0b9049905f60848158815b31cc6378255065630d40f28305166a4a2440e91c9064a308c0be81e9012602b4066417d98e631bc3b08255065630d40f2830525122094444852b0f5a25444fb8261067e05f403e8095030202340c580c30132028462c851d03ae17a48c18c61094e2a320becc7318de09541958261067e1d8461a81e5060a4a2441288890a56208c45a927509a6254497a92f918862a342538c6106de146c94f842b02fa061c08181110b6a1c44382870d246a185c23981d70bd612543a752f9860a0cac61a81e524ea134c3b09289104a222429592f51886042494f52f78da64a860b792a0a5eb12c454692f3821249ae8fb929884ab31dc6378c73060a49ac62784db04aa30d4978c1e524e909562df84db0ec20c1418f8b3518461b2495792190df2068c4fb88dd1022095417b526b98ee31bc639830525e2096c61a81e524d549969328616a5e331dc6398c6f060a27dc0f192ef186a49ae93a84d309ae4a24634882302de22d493552ef860a0c7c59a8c2324c64bb61278ba8a5d7078c02a84b125d314ac923814ea5cf02540888198a4331d8490c924e89ff1dac27f852ca5cb0f1c21952e380aa12c406392e1a31614aa96fc09f0422030c8f692dda3921ea296dc6cd0792130a96cc3470f82053a96bd18505a14b560538434a5a717048cf52d18d0e048424652cf824e0b3a938c5f124e14b360508435075e1862965c54905014b2604f92c78f2a4a0406152c5a4ce185a961c179099d4b060b386cd05ed4afe32e8716a57b0dbc1de52bb82ce130a95cc27905954ade1ed8c68a56b049c16852b387161562958c3db09954abe3ab84db0b8a4ab690c8528a55704740a752a982de133a953c1c701994a9636384c2a54707b427e852ea5430f6c267529f86de10ac94ec71108f94a6e2f88c58a533079c0848198a4d731dc3aa8b35065e170436f8617099e17c4935529787be01ea94ac3db08794a4e05085f10c2e22e442b843525230dfc1de52878eaa4a1c92752638d9223ac2f98211115e47244089263048906d636486f9036a23748e48244a51f07b4946c4f90a654a2e2478c608c3705e436f84ce84ab084412a46158c361c9430a425584aa2ea2943c883110e22b445a9286a5131d8c3ca52878df21cac30b528586de10aa056c099015a2ea42f9928384220912940c7ad104949fe0f287650f2a2094444852b24ea128c26a8c6118d249f628d84512301) (ReplayFast.packedGroup 6 0x460a639c3db18e521663d8885898ef496c0624c738e661cdc26781c7204131be40987ee98d317049434c5985ee130c40d8816989f22744474c4388a2210a61ac16105e9308e2c98ba9913a20b259ad16b01992a360f6930493ef1efc410834a92a316c481045358b0a0e7a12cc36f084509260fb8779251902b612480ad04be31ca056c53525fa31bc12482590126313c064808f01122a3461a8b3503d202b44a885c313ee2ea41848c23067605b490e921718861354634851923024d1c0eb4c43a28a16a41288228975327dc12482590126313c5468c350a6a4bf463781e9015a39cc93f92f118861354634816f2302066c23383c493ef092412c8093189e2cd42e18a8d186a14d497e8c6f0eca0794064807d09a613dc2948c691106221c42688b50816185c1e383c90bd6408462c4535849209640498c4f151a30d459a80ad18ee0c5c4fb4259951a30d459a824903d202b429a8c7304b22ea48bb9215033a308c0b583090422089482045359f7e14d28bbc5090a6b09240f48c7722ee31bc8ed853518e5476e63b917718de2a3461a8b35062e02b430685c121be45f697c85e4a2ef2a3461a8b3503ca4c527dfd2fd18de1d8459a824903d202b4066815d013245ac62c850b09ee313c63485c3268113ee0fa84fa98c308a411285b125852a3612d824893ef171486f825784be1792125c56d040909264fb8b3504ae4bf463781e322fa30d41248c4f049605bc0b68c691846135418492748497476c125825318e5092e1248c4f23b6095c97e8c6f22fa30d43b291771f7e01f44fb81e3166a02b42e1929b24320c2461186d50602083c038824b012e00dc019819b0386079c54692e318864c7494984d518b231a421f918106fe0e242218c612517129c08e852b091249064328884a43327dc12b92fd18de078c8ed8fbf00fa45f461a87650492313c59a85c3253602b4739927924ea4bfc410882309aa06c40508865116a31a462c86172302182421f872d088611441bf928a849345f461a89f704ae4bf463781e3166a48641848c230daa4c9c639816d23b6095c97e8c6f22fa30d43b28fbf00fa27dc0f1924126a649048be91db015a095c59a8c3524320c2461186d50602092c110824905fe3efc0468095067e4bf4637876522ee01f44fb81e312a21c7c764871d0c6e4cdc39a81e70cde2a342ac92e318860dbc949858707163162920d24122fa476c0568257166a30d490c830918461b54180824b0442092417f8fbf011a025419f92fd18de1d948bb807d13ee078c4a885b50e3e1c7431b87350e724cdc0f38a8d25c6310c337836f0ab210842c3838b07e5490612b8b3522fa30d490c830918461b548bb8fbf00fa27dc97e8c6f03c64bdc2678c59078e17c4050930b086548668ed825725fa31bc8be8c350eca45dc7df807d13ee078c056895124f24b1c4128099014222243d68c590a56031c21e8609087e0f7420b84130e3e430c1d98c430cde197495951db84ae4bf4637917d186a1d948bb8fbf00fa27dc0f1932904c145de7df807d13ee095c97e8c6f166a134c8ed933d25da30d27dfc9f704ae4bf463781e3166a02b44a8917d186a1d948ed819f22e645ac90c8dcf1f46372c7df8309184605b436a921506020bfc0f380e3151a4b8c621917704c2088410f9241189e13546348111099e008c1f792b7871a0132920c0ad166a45f461a92191f460c24611816d04ae1b54180895123b6067c6e78dcb05fe45dc130822126623e528bbc7690e361c7431b91770c3a48dc34c874ea43345f461a91db04ae4bf4637876513ee078c59a8083189e48646398261248206ec0f38a8d266a2094444852b094e12c46308c4306de10ac2da929318b20e241dd5241815a2cd412b92fd18de27dc0f1917d186a476c0418c4f24320984639916b0eca48540ce8c2302be05bc1848c6924f21b3440e8823102222d417b820f0466185c2f5824ca43302b48be8c3523b6067c12b85dd26bd476e12b92fd18de1d944fb81e3166a02b4269850b09ee49d42948c4f0612221c0418c2323124cf40b686d50602030c5d48221043e02841f8843d18b145f612b80ad109f07ac90d4501841e0c0212bcb3513ee02b463b8257186a07843ac831723b601f496492c71752028462c843d243231bc0f685010a661dd463985c121be105c2f2450198ee095c61a89f703c22cd418b875923b601f496380a118b24b245d4843d243231bc1e38795104a213c269850122fa313a90cd27509b6135c95b8c4ea3b72cd463b8257186a0c5c4fb81e1015a4c547d18c6f01064be4627425783d6095c637877901c1095e8ed807d18ee2cd44fb895103c61d5c90c8c7304ae2ea404f933d0186134c26d84d70f5246246278c6910a2221c04a816f240a31642fc843526720dfc95e8c42a43331dc4fb8b3526224bb28edc1eb18ee2cd44fb91db18de1de42998501189e020c2e28fc304ba17928edd3650eae27dc0f181eb23b614a444388b51106213459a80ad0b824c4430b8ba90e5617c490c8c59062210f461183c7242a45f4920536584ba31ca9b1c1bb06a14d868c59308a6bf1c7c9aec471085521ce4398882a6b707b429a535983da140498253578142030a9aac50508554d4e20b843d18b24d462f880a1233d4d3e2df930ca69b218c440852aa697222429453498f22185a9a3d1850341))) (q (q (ReplayFast.packedGroup 6 0x22747b785b70b1d37d66d08eca9bcb050477642179b42085c7654da186760cf474d42179c9a38d49f08da1042e37d476b803101ae189473282971d2e3baa10bce4d1c6a085c6f24e4d86760cf415392929bcb0cec19c8de505424f2c1974de5838207240cb4217a7ae15b49f093c9268e0a8470e8de51bc23964018862501ae0d4c70381f91cc636642be88cd008620ac8c9877d0f96085c1054de5a7920a1c7268de31cea035c73d8d9d1bca3bb61da92289d2f1aac328923901f539369e482870c8a073c39d81c10e921aec0a98ebf06760ce435592231bca37bc6c6862500560ed491e4de58282369a6d0c645039e0cec39d81c10e920ce46e28e970ada4f249a382a11bca39b47268e950d7636840a986ab0282488a71ace350abe159c74a4e3586760cf471a85611dda3a6e31b82a904fd38d61318e3505523a6aa15c015003a025aa14c019012d015e021814100ad3e263128f88a84f1234a12c37f087d081e70381f906760cf419c8b3b1692081c10a87caa8470b6c1728a60a84315242a985e6a83f16fc8cf541d8d561942a0dc7bb1091237e2cf88de87af12f41eb5419867e0ce4130541780b21fb42c854158d5e164a3f0c57b0b211e963f087a5278d504e63f82dd19c550468e9836aa81f00ac1b591d300b1503606a8de0a81720ac1b55409805620d4416879f113a016c16e920ca80f0b741728b3a90cf15342f3485590aa219aa02c5450a9a178aa01c73b0e921aeaa00c04500b54ffe35580aca7fb154c33b4e3586760cf474d93cd1c6902160328084845b16c403c822c989f313c2c953fb8b3e1f2a076d3f71a8203b456d53f995c64fd69fa8c98a7ef11fc8b884a5095a2b7a9fac2d905ba33c29f9c3c323454fc606a82911dc64fbe91c88ec9dc7157c1488ee290771e2441d53ed95fa135458153eb8abe164c45088c50c96136c26c8d7e945f12b42598a2e946728cc4db84a714714fa628a80a7037120e641c8780a7cf268c16d89a69dc7189c9f14edfa7ce4fa477186ab1dbd4fa635786ad1dd94f9e72e8e630d5239a29f2c14900b54f8e3548650975b2eb416e8a64a7c30cec19e80ef81de190414253df883a0df29eecd0105ba321a9edc6ed17254f6619d833f27852d165b082d916894f5e19d833f047d4f5616d82d927a14f4e91c80f8a7a303e491c8650a79f15cc8f753cd8c6e09fa9e5d3c90382072438a8198a79315b48f753c780ca021a9e2c3b306d54f0e0388224a7831cec3a486c0a77f051407c53bd95124eee54384d7151d301e6038a7f05b2309a9dcc8c50ca14ede8c5938ca76b17cc30b538b895a4e2a9d9c31511954ec619986c911214ebe9d78c270616305a9d7c30f062a32aa963c1e1258d18ee31f863a8df31b2437c53ad8cba19bc9055321814e4c829d5c6f32696239a9d4c889103614a40d184c2a587078c05092c30a554e9e1d8920ca74b010c015805b23a60d9a3c1c1d701d21e0a9d1c1790dbe13329d0c7670cca1af28fcc75723f105460ef805502a14e7e05480ab00454e7627e939b8ee214b29ccd28106951eae36482f483ef07dc3d553978eae135c29453958ee203829c9c76527194e460f19356a71f0dbc23d538d83c614aa164c68702420b229c5c11d0cf6122a40ac80510294dfe26b8d4aa40f20244464d7b8966129c6bd51d9a30a008c13a82cea35301c48d44d4f9a9e47645c4516185ba4dfa6bac2dd023619f41644d4fa3b2360c2e28d4e9a37346c85d86ad22c1346e35486af21792bc668d8b0315a212a45784d1ba40e346c6ba538397162da425a8a56959b2b342589382a71304cc25052e983be4ba29c3c6c724fd2b369c28d1f09662b329c2c4a5094e2b529c1c4af09462bd29c0c67b0d694dfe08d9372a6fb05a40cb40ed896645c2074c0ed01d2075a9bdc5c30b7e2e4a9bcca5d0b7e29629bbc5c316114dd62288498a2cb044c0cb510da2ca44329b9c75d03be12cc974537183ba0c543ac82df068d4dbe3ac86c709b24c0a9b6c33b02da075a9b5c16d06010f860b783e1099d4da6283809506f610aa9a1c05526854d9e0f3812302a94d9628392e7255a008a9afc7610b821b1c26b86f892a308a43008950a6a7182405c843ea52f05ac0599296a42b048490a535184224b029a3c2a7262d4d0617b8795267f204c40f47e980e21fa2611cc2306d11fa62d482288fcb17cc1848211047a1f943f491c9104609140d39288a6770c9499d527983ca49e299ec6cd02ce4bde40882f6a5771b3495d44f389e64bda90ec16d24394ce60f091ed0ec6472440e834a98df1b34637533791224cfa99ad18b01854cc63b081e326a11f163e280c28277078c28780c50f5246243c78887027614aa994c4510939474628784a7023a47442955311a62205cc13e53278086083298ec055029d4c460d0931104fd4c5636386f891ab0a0c46a864109994c4631f84cca60b04ac16552ed813e466447552c388664ace42a8886a55b05a40818198a53709948d2529381c609f2946c133093d47e629391f90ded4a1e050809f17d506d610881b4a4ff1d5c95651dba3b6114439e84cca4330d841af84caa42f129c6b74c6f842247b463782f6a2c708448f6412582da066a091c507038a0494091929925ce458a90ac687058d476e22884cb093a0f8c2f45177910214a27dfc177099d042e0ad81590216) (ReplayFast.packedGroup 6 0x37b40528235032639ca3fdc46d1d59007e6f680a508da386c7568ec308da45c4231874103961d1c3fd8039287e15b4a2191a1268e0a1c68f864305fe20ac418882d2326231444e801f1cd6391c7098db505723a5a00fcec308da45c46b38ec3003e364c1da920d0a7a19426c9cd9f045e364a00fcec30e96146c3a3851d0b52007c11585750b0e00642c983a307391fee23684631d0a0d5c0338e8f0ada4d1c71b8edb1c02368c0fe80db0ff6010c3c54e1b814a37b42368ec31d5a386c8b8c5610abe515474e4ead805e009c6d14e1b814a37b4a46846d08c63ab441587f51db6386c1fd8ea69c3702946f68ead106a1e9ca468741039650fc17f8087278e01840338e1b0b5208aa76dce8f1c6e036c3169443050e393c13782b91c013ab62368d1f1d1535fe1b483b11d71347ea3b8ea69a3307943b2834b235a14c2223c77d088e1f2a052cded290a3af40528ea71a320ffc76187390e8e1ae475c84670a2e146c6bf84bd1d5a347c1b7810922e13ab61db8daa9aff145c28d85191afe352c6b7836f0946347a68ccebd290a029475383ff08ce3b0c75685170a3614647728edb097a34646b694751a8d346628d8519094a12bc68c836f1a7d359e7568d671dc9347e28b851b1a5a347c08493849c0b15f4702485990b210ca6ffc0a103c64b8406247878afa3802133c3572906036c3c340a5a90a02947428ec300ce0d5c6d180271c023a441db8e9d0d52157c28d851903f215f40218593113622848c9877d118a3a5c239836123aa525471b862304ce1942052c747290a1ce435c8ebd1d8637fc0528ead8d523ae2052cd5d014937fe7618dff0afa384a6ffcec31dca1d1c39c86b9014a359e3578e6a9abb158429e857d1c2600bca308831118a192c37586ef1c2250fc6ff40a5880a00bc2b0835300fa146c28c948f1d5a3b94a30882b1ef2524c239836123aa391c0fe87cb014a108c6a540a58a2e146c28e83cf1ace357425381090149525628d85192899524e28d85190a7e188c1eb944d1db5523e017856128c220c4462948f08e552460718282a91f158428d851901ca117431185490ca20a1c98b548d8ada4d1aa45c57d1c1d52262d485e0a90f497430b548580fa070c0e594550331520e25e8e22a90315c4a3fc2af04090aae31b80e305560a0a1c2c0470b020e123c3c7890f0d51f691686b6a8f7077c0a687bf28f3221429543d18b3a0ff425e83d090cf1514433547787f6445aa3ac36f0952348a46fc23311bd51ce28d85190a3a0fb41f5801d28e3154c22e4e8d9d1a20d2a37c5190a3a01e42d883f2a8bf145c28c80a50792517a052c5170a3a51ba051c0a3014a1df2a37cae7094a2baaa36c1c30396510c9e48198a8d715c48f7546985f20cbaa33c51b0a325112a32c51b0a3214741cd839d0a9a00641f95463a8aa1c5aa30c405222d517e57c84a515f95176339871aa8b703e4a2cd2390ca5515e089819aa63f029c98f4d458a36146469f84d71a89515601c91a0a8a7041c98b5451a4da14a23eec7dd01e9512e25c944990da20b2a19c0d70c4a46ca6eccdd906954c063b0924f24db497430c47858f461e126ecd26d104537560f287650d8e135c18a93b31b874c0437b4dbf9bb23754a24944b1b7e3764a1a8561286e228c419836507ea50eca19846f1bad36fea258dd51bb21ce43a38ddd0d721aa46df8dc2a89f146c28c86230c4a374ca26c0e508b936fe1438561054e36fc31394370ca2510646288a09b8750d42b080ad286e228c419836b2882370c14a8dc0a89737646dc8031286a15841b5882d113a50dc6ea94498d5e3702a23c4ad18b951161b091d4a88715b498b5441806236e4a1fc56d287b0ab498b543b8a321474a1cc5a707d550de2b08dbb0afa164ca1ac3b51b1550ce1fb84051b9150c633d811d0ebe0b941a588210f7e2194468814f091a0ebc35b542f8dbe05e418053038eb21b1c981542da45a1ad2a0dc76f0d811b0e3b486c2a3bf0354313829101f2477c13853e186ca4f665d48590a54f0ec42b09414946706ec9534a2f945e28ca9cac1f527294f56023820a87af019c1ff83d6a7971d14310538985f208aa949c299109148f636984c8a41316a42f34eed8b52178a775c5b107e13b5e2be804304150f56033859d07a901162bd83af008a0e1276ac2991f12506c4634ecb8b3e08cc9044e9b8daa1c6274bc57d264d3a5688a8780907720ec22543d588020f52746c7bd01f139d634d93889cdb0f141cd4e599bc61ad2726c0930bc938d615c8e649c47036c316844e9c2f050c02d400d801a09c26fac5a70bcd37be1858b269bc7209c46b4ddf8ebe1ad46e8c8d7104e0d2a6e2c75f069536de29e826e8b6f1df43d9420786760cf4103827f84fa09fc00a85490409085e45f864c840f394c6fa82a1050e085c6d08e4d1c6a4f8470381f9040e37147468e6d27b20d643128f891c2e22fc2cf87cb0afa3a52103c2871c0e07e41a982071bde36dc6f1862527b21bb46ef86530b3e22fc3e5857d1be5081e1a9873b0b6a1d0c38c8287067a1d2401885b71daa189406b8dcb27b21aec7148e7b04621bb47c48dd1117e2e4c10382db168d374619e833f06722f4c9ea8bb48b6f1cec2da87430e320a1c70381f90e9215f435586bb0b6e18946e88e7527b21bb47118231172516de1a98651117e231c46087cb1066)) (q (ReplayFast.packedGroup 6 0x37f605085f1086937ee038822a9bf31cdc39f87169bef1d9c35c4ddd89aa493a6ebc1eb06a1374e33686be9b930b6c16c8b029b8f1d749c04dc18c4e09ba6dfc75d03be4d349c54dbd89ae2b926ddc711033536e628d85191b4b18d422e4d93828a050c6cd4d7f8c6e19da467c863119d224e2b488930e22154c2f04d5d86de025a68fc28704092ea62838198970f1c442f0499981ae4efa49bc45d08f114f62be89371bf637f429e82890b3924de29e82870af615f42ba8dfd126e384c31b81d10e8e380c16891dd00360a0249bc53d052e16723c3c7990f6914f62ce857d1bfa383435787470e721b040e8851b03861464079814502ae247429e80d701aa382c8ea8dfa8a7b07440e180f302ae15f47068dfd028a1d1c39c86c10d5e145c581851b15ea128c56a851915fa14dc29e851d24521e1c1b793f728be1354702948b239a11ac6dd8e13005a4f4c9f148f5a3261e5a469c0430b261f3410548a780e208a23d3c77f288e2a223bfc4a509662a12374c4811add1b9e2b5803727bd172e2da84208b3b01846f644458ca251042c74061888a0644030446f8a820d92222c061003e36e476185cb1bb615742318dd306b237046dd81f90afa11bc6ee86ab289e11b46e3943711361f2c222859d1b7a51bc6e4462383c646c22e5cdbf08da371a222c1fb0aba4fea030c7410e7201846f694631bda018400f84450b96375c6ed86eb28aa37722e5c0392342063c2e58eef1dd21bc474045cb8b961bac3778ddb031e39fa2e5cdd71dce1bb40c78e78888b37b401c8061003e3b0c39c874723421aec2228ee91cc21aac73081d10e8e0b447078ca9057238fc2bbc0e3054e4b2c9a344458e721d1c01c91a10d763b0c0e88445055a4c5c2ad857305a2063c6ed8ddd1b8e36ec6c58403286a15f402188b71b821aaca048ca8888b1ce43a3803923421aec72b8e731d863b3c3558295022602b21a3c4bd1ca1021616f814d0f820d1a030c01f1bda018415993c91b7e11c46e340619d7a50fc76187410e72070c0e587470e36373c9e482a71ce63b3c72b82ff06a21aec37786ab19aa2e4c1848d04803f007ca378085287610446f68ead1c42146428e85a707e60184a1d841107ea3b0c745943f1afe39cc41a87a707db08bc04340859bda2e1c745801f088a3b0c1f6855d005e101c00f8b87010a347c23185771da218942378ee48aef3a44a378e2506a615740fd859f11a620ac3e5857d1c1915065d4920c810b2e1c761946f0b9602147128e19005e389c204855d0dce15f46fc40858b962e1c761855d28de07ec04285410a7a188ca4a8da50aee1ba47488e8f126e226c2c983a30756519474146e98c46525429e855d005e101c3738ed10c5a38f415582ed0efd1b9e1d893a717520da22bbcee51b263ba2042c5cb170e3b0c2ae87410e721d1c04287170d7215dc6fb8d5d291515de2cf823303f615743c38e931d3a10243758999114d02162cf81fb0aba38b4a4a80851d1e1e1c7008359126e519444d83a30b2502162cf823300ca1574286802f080e38442bb85790afa522c70683b106d223d43bf882b106a1ba4373833323361e9c45e8219010a1fcc2bf4e2d8b3e07ec2ae85190a3a153c2a9863507e600648ee8e011c2215f42bd8e029c2315746fb4e019d1e1e1c7488e8306b2223c1d58fae9bef0d4c2cf81fb1c0136962cf81fb0aba37dc1a98da529163b4c3128e01a3c2234a6fbc59f046607ec2ae8e8f0f0e37dc74945cb970e172a6fbc35908121bac31288a68b9751bc76185cb0d5238947488edd1b4b0d4c46f8fd111a5172ea378ec31b4a38947488ee5046600bc20382b30b960e8c1d394651d41172e2cf869f0aba23d42e586e30c4647c26d2cec30d5e3984761946f28aa364a2e5c59f03f615741a98369105620bc3e588a90b12172a6c9c4090aba3a74717802f1a3f0ec41b48233106a1e9c9e34b87970e15cc98b4b8780fa070c0e582ad22c90fb67618df707da15842af8e111d310fb6761801f1bee364c76c946f1c5a2e1c68f85190a3a36941f585990a8e0fb474c802f28160d640fd87cb0c5a4d1c72243ed8a3214741f6801907d615348ee8ea31d862e1c68f87410e72145c28d874708e211b477787171dce3b8435c86250d5212049f58d451a81369676d83f51d86007c6fb8b871b4a0da474c8e11170e399c45088c50ae6364c76c80390c4a08141438e010ca1399e68f85931cce1aac708c4711ddd38063558e669b4b20b444e8b871a3e164c77086af1ccd364e5c38d1f08ce51cc74c846907ea3b842b0802f06d23bbc41686a91f5d347e2be8e10970f0e8ca328ea307563b8249bc59f23361f2c765862d0c4a0bb471b82ab1d391fee03e842a888b51bc71040a5876a22da00fc4451b4a02946f6801f1b2639ac033846d088a368c20387fb1d8615747548d1e888b02946f6801f1b2611b43fd8e6b08c63b0c742835700ce16748b88e8f08de3b0c3c3855d0e72146c3a385191d3a189472786bb0d562e0c5c38937088a1f2400780431c0145c67618d93014a37b400f8e6b0802019c3fd855d076a22dc754c8350f4e021a742c55d1c0a3a1420383b5116e20b444e8e51241a1abc7544edb804e36c26bfc5611afd364e00f80a51bda364c735c7fb08da3b0c8b88e991a3e399c41591931c2236c474b857d0086386e1da94089b27) (q (ReplayFast.packedGroup 6 0x3ceaa7bcf4d22020ed489e54f582823fd2a79c01d050550c6a188c32a9e3160c1cd54ef803200448c2804ca9db1ffc40f4ed395a20b946964af19da62b7a566cacd15e152cea0394b2a04715f481154eb85ca0b8453f54e9a9d237e66fc94eb094a25caa74d4e9132953ae2578df8a9d32634251897a9bf3262c25489748b5719bc6fc43ef8b560fbaa73c63723e101be037806d03ad53961329214a9c701dc0eb4d79a9c635e42518d30a9c712bc2528d1ca9c3041c91054df84c64692a6ec1c5059d536e23a847d0c6a19da87bc67321ed536609994b7059d535e3a984b309b6149aa6ac4db09ae3122908c6490eba48425cac2dd1729534e2e085c318a14f7e39f87370e32107c38d445789e2115a4abc11b0cfa4f7a484c90905ba255a736ce6d0775534616a8b3aa99f215c41254cd821a056258bc09f162d182e2a785530c15532e16f80aca9931cfc39b85dd298f141438b4e5985ca4dc43248e5888a7114c24e45cd838a1732a62c36f08f9530e1c48498a983168c2f054bf82da0c8c13982fea97b141c0cf5211a422149a923c73f0e6e0cb438c50d58b46178a865c389295d139e30284e68297491c0a54fa5a1aa3e9486554bb85b22d1a22bc4571c7d190e39f874508a61984321427784ee0b32a5ccb5705b22cf2a03c36106ba12625a2d407168952de1b086410ab152d639b87450d8124d649a8558970752d45c584a3170552d625784a916fd52ce2f4849ea963114c8fd54af88a61262a55c757295552b605d81d6a957136c29154a982524ca2908c8851106234445686b50e524842a53c3250e3152962048fac9da7342425a8d5090a73ab44298ed2a947077c08d852491ef1d4c18b81dd11ee0c5c17288caa943141c21552cd85ca4b32a4fd49f05ca0b84522549f94960b8c593478589ee4aa2043c785010d52763ae852aa493007400d80ba8a4b49242925047a08e0ed482141218242122a5a0cb8b05ba2d02a4dcfc10d563f12a4ccefb1f820ed47d454978e6e1d1435d549586420ca41415493a69a4f529f5d3eb1a5612d46c04ca585ca0b64652548f82363982a45c7990f01521618992b2a4e71d949398828a90719ec246547d8ec214aaa3bc7610a4543de196871a9e8743dc7a15475800e04d2a39c4b10966338a47bc8f7103d51be16f82d9164542e637886ed21715196366889096272c4c1728a42a8c704cc168546189624e32a2fc3250e394f562c093d4a89f06f424f511d875a44729c3d3872709511e6c08b07094e35e2a20cac919ae0b9468652d98ebe4b62a1bd4372882268416b89a2a8830b7417189e2a86f280c05682d5136d50d6a1a80ad181e0b745455435a86a0b8c16b8a9ea86b329416a8b06a8632b0c1718d00a5b3077496c52938eba4a4aa16c5c119e550762e085c31a1d50260bc8302a7f712cc4da45d18cfa17447e847cd8f9a16429fbc649285a14aa7a3c64927013d0e7ac8f471e854fae25884b31a614f8e0ef84b30cfa046c3ae93e2a7d313b42288472a7c714ac44293df8f7e20144688e61029a0a4435a53d38ea6192435a53c589662e229dfc75d03be12cc29553a794ae12945295387896612b45bf538594b62e2c2538b82a69b1f541048386a55712b495552b383ca4aca41fc863107d4d0e5b682e516ad4c8e16d8a46a59b077496652e7895e2932971cb370b7e2caa96dc19508f94b3625992b2a597038c14052c98a6246b441452b38eca4c4c41452a78fda0162950cdbf165903a6074845ca52712bc946d47d0a5549d6015805923a7474c45b5263a45a14aa7d0c8870c2322d43084b55906602925a4cb49062a0c1c5aa4b4996920c3c5b14f9f9f420fe47cf4fa587f63e92914c071012d099e0338266a41b2de45a6830b16b147862db80faa3ab00ac1da80431dae474647a8058a36307a40cb51a1823a4ba28c0c0d51b81099e0fe82669bcb15846f2517183be474287ac1db25c5434e2af941c87db01941f650c7895250c27c4c2991f113b562b18ed4a183135c9c34151896205427e8c1db2685048e0de81229f5f0c449314f3f83c24b22477c29111dd380e0f18e029b7f12946df4b878ad22e1a774c02f28ed1b0e19d86c29dcf15f49534edd805a4a4a76dc02f28c13b6619b93e89da7029c9914ead82ce4b6a754c50725cd3a8e0f093089d43078c93a42198466086274cc12f05a10f8627a83e09d270c9c4274e8589ea4a82466c353119920a63b2882880c303cc0304e838a32460273cc32f1ce705b418140a58ac2029210cc0650b3e0862735c56727890fc626383f0966b07a459a443b87be02cc21d4e678d364a32722c4f11c89398633e82c69ca314a495984349c8b114471fc16f099938be3a2873f0c8648c21f9c3f3084138b6025839c9c4f07140de81989c4b01240eb4431814210c2055c1e90156075a70cce271c3238941d791049c3338647a04e279c4e386479f4e27a1ea38961da83a9223938667a883a71e89384e0ee814c921f243c2ac4e118d3e4fdc6a084b315b5371e2528dc69c1f138442fc87910bd38360f281dd1605382e705840307f2434a705d0c707fa430214ec265053938162d880790a1613dc1f84c738be2028441288230f5a215c45a92cd0189139e30085588377139c1ed8c730a6606ec0df84cf0e7e4082701c09f266a493a46dc76511b538062e087550c2d) (ReplayFast.packedGroup 6 0x57763b795ac80a708d402955db882e4956039809687a7145428883d28893189428885130891217e28885130c4a495442f8448a4ab144428795da86db1444289862524aa0db2aedc6eb09b9495692a84488973144c28781430972112caecc85b10d5575e036807320410f4e03383d2908b2114225c5110a26035c2254069a33601a410d81610ef95756316826eaba7009c02c4e1b8afa010c4158e1b23264c9aae8c03d0ae60812ae7d47d248212322e4c6ed0ac61722939c1e524e5174625a85d09dd701e477555cd865a1c7aae5c64916d946e634b849e8c7b0d8422a92348c7318f431c874e8c6718cc318874e8dbb46e436e85b1060157260f095c7862e1e52ae2c101021e48d292cc1e106121e5272fc0a724b1397672f8e5d03ad55263b29548ab872094444938cab831cb435b55bf8ec655260f29548ab7b1a343458558ab770d2c0d888210f7e4c727e8c1e105b227dc7e855b98e561bd2adbc37f26a556d62d48dfaab671dccac155b18ede48dc34586570d7556be2f88616a73307849cc55ad8d1e1ae2ad5c68f1fb30e247ec81cd087d4e669cc80c4ab53546407d5483823a12b4a41559384c202e4304959308794c760ed931cab4f1d849c64dd18eba0b846e88dc6ab4b1d9c38b55a387124d4aad0c75b271a221444388d1116a1ac4acfc72d0c31567617291aaab37195c6fb405f8d1e127a02ec05f00020172accc2af28d5565e191936aab2b043c04a819eab1f16143a752f5a75e563a5eac5f10be62f52082ce830da611a438b40ff820a03fc19f923503ae05ac97a5593a42609326d2c1e12ac90e7623e8da508e90126024839cab2307843ca558f99ca0c1c65d4c7383c21d8c6398794a8bb1d6ca2e558da732030aac5d58b16522d5c18a8b6eab17562c61383171889562e189831919c956262f89564ab0f04240cd55858a8a15342f04def87360e7c0249020964b2c946f78b369b870c543ac8dc326e1560e1938dd6ab03142438f557f8e7e1ccc310557d9f1a3044421552f8eb654baabdc32b243555e628493418ce61c7a962c75f03ca46ac25793128fdf0c2410887630be61fbc12281a7035e4d023f7c7ef2392204c40e82f703464a221a2c8570fe103f63b192c5068903de07e800501ed55de0d78432a24345641d79120aab31d843ab8d029f1342441d890ac80af00a402b4ed58ac63e22349c02d1da9114e3498452a9cf0aa4a7342778d2a09daa31c69128c5523e16e948ea95f1a4ca5752d58bf24b52735c02b1cd5115e36b84568f0b1b4c3c254b18d2652c29d3c69b28c50f8636d83e0a43b0c9490e444786b2111a3c1c35d0f05216628a8858a3b748648ed5205a43248129c3d55928f94e169c29387274d55d68578f95080e4242ab9c233207d55c63ae85268297077c0a5556f880a3e52a6cd4d9108555b688084051f791f069098422829f053c3e08342aad70714266556989ba20be43c882ea90f1d84a439476aacf2ae42538ce8aa9b553467f525f8ec2497c30b5563aac6553a7d0c7611f4214a2292c1df0a495596ab19288a18f07748635563a4ce54d28d9c0670b6e23b20f9c1f30652486a023c047236555863128652a8a31d84a28555fa1223ca41da90acaa6754cc6865047a08e3c62aaecf3721ba0ed48614a9985b62a628dfc437237d056e8c1815aa98f19cca63555b968a292aaacc76124d9555e0ff802299070b746415323968a4c8c52d52658ec24992aaacb770966293aa32c51128c9554e0ee82e52a9d41267e190df045e4122932c5c324c95546108931eaa5f51f42c6926ca8bb163430c534383ca077456852478ce651749234dc99b9254bc1728a9c92db4d0c5264909921225b2aa7c7630695553667b84ad1581541616d82e5152d2426a8282e51211552ea3b925da4ba1852aa4d31323555176aa4873f0e6e0cb4285945caa93168c12f82010bc5551e2b583c4aa8b077caa1c76124c9550625984b519bd54fe0f287650a5646b493c4fdf82863f7aa9ec6670d7554ee52d84b116d954e693392888123022c0489184aa6f06f40e680ccaa6b1d8c30b553389662b22973d38309664b9a1dec35d06b60ef2a98c827105154be6e48ca098fb2acc16c8c7c92db25b448e552d96160b64654552b8ad235faa94c3fb213d4fde3ae93f6aa4f136c29452638eba12949318dc6aa4b39840d682f4aa4713bc38b53d382de4a626f1cde327a55486023820caa3f044c0cf551d822652f2272c4e503ed546e27592a8aa331ef44525517a15a1aa48585515a152544e8a086ab227954460f2852aa51b1d7433d84a52519542ea858ab6a9bb5374a888a1305c6269aa88c2df05c226daa6ec0ad13ce0b944d0544f84e6537417f53e7a89e0382501ca0327ce0b9416e89fa9407284c4db82d914050e5e1cb804c926f13b449b50cb8e8a432c273550fa20244fc1fc912497e7129c5f9550d896612b45f74a2f826e28ba072c0e508e5542e1718c26aa1306f416854f59e9a53d485452bf8e7e1cdc95f5507954a0b6c548550592120b6c482496d92da0b644af5447a88e541ca828b00aa0f12cc2568d72aa0b129457955038b060e82a80c5bf24fd4f7654f82db1585329665293dca9ff115424e54fd9e9a446c1d7913ca9f7338469882e515a553e674c91d8987b311461f84d718793cd6a7c83b1076e3cd2a7cd0c90766))))) (q (q (q (ReplayFast.packedGroup 6 0xd741b0849b038a501c39e96952caa098c26985570a960d6c4c384b30a12265c47b8677129611e4132819305fe258a47bc1bd038a155c2a585550aa245940898327244e24d44b386450b8a23da4c3c35d280e1d141af83610936073422081c50e7a1344b2c96551cea134c4ca8993130e077c28496970792266c440888d10a221c441393211d5a24fc4b2966305fe0c8cb15569facaa5a7c25884b513295a7eb2c9655122e12bc48e569d8ee60d42b4dc5570a9615542a88995132e5a2c4a5831912695a2e089866d244d47de084912f83ce47da88cc35d06be0d848978481223143f6336968aa1e743f424090f2ad3359541ae836109360d7ca0381c50e7a13444c99659123a19e408a9695058e201c44481bd0e6a5a5c0708994ad2f077c284939713355a561ae8361280e1cd4b2c96551cea24144af84b3249a2572b49c35b06c219dc23c56918d221af2b47c4fd131526262ab854b0aaa15444878989131e1b1c6e1568d8d220b32774cf7910563ba2b45c10d08f15a260b682fcacbf597cad35687801e212c1ec490986a22422b42c99709b22642b41c70f0bcd5a062838472acff0d6c1ae8f432cfd3a8e3d68ea2ac4709cc16682cb0e7a588ab3fd677077a5334485811329e959f615782ad08f159ee70d80a4acf31a44a0d56778a96005c10251d3a3a6016ab3ac73d0e661af2a90c5812a4159ce1579671a8aa067ab37c73d0e3149962f9926490a71354429566d83c6030ab35c1e3266b4cd429441b5862206d2b34c1e324bd599e2858428accb0cacb0c49838966129c4c396551305595e1ae83610a261454486965713054ba608e84a725d1596e2ab854b06b60d8423a965b08e555ee0f5957aa24f0fe48935663849e259ab30c5f12a85597e44391892721597611a9390acb7044c33b552f895e54ba4b3c35b06ba0ef470c8966acb30d741b096578252126ab2ac68f280d594e0e281bd033559461089650a43305bc90c5651a7224b7498f472181721c82b27c1690202066a467c67b05ca4e2c46786b4ac9b07ac193819aac9716fc92f470b8252055a381c70b0e061d3ab24d649096a12bc5445649987e12cc53f52b383be079456151db895e0b849594eab880e0fec7554e5189da476a2d1c5a30b4a1d3a053c0a70bf23942a56c06f295953661c7869b29b1591634893a0aaab55545b953fd8a8e4ff2a7fc3f9213d303e607964505b20b5461946638d1e53fa1f3c0b307cd195e32b86630ab1591e3b99612a78b4f1452c564595160b4c56152db85aa2eca74dc76d1d35321eacc92da981f303c54f82df190d4f662be93d8ac87515435f53fba7f628da138c62704e1590689283fb1f7958fe06980fa801b0bbc006821a87cf0f9c810563d8cb256b2a4ec1e3293909be313828b04dd490e92180f68a830ed42a080a48f4b1e94765563b871257aa40ac30f04ca4a6c40a9214a82b15f4a0a53e580864f927edc4071fb6417a834c0790b6208a27edc40920d241b42368fdaa0d31024834845f20d941a678f802d081241b4834846b20e641ac2b1814320de1aa49e8829720a158e61fa8e94ac6f4a04060563585b2558aaf3c7732bcd47d68fa8676ac6711ac0cd5631850e51aa972c82510ae17c405092e50142209441187ad116a030cad7807d0b6a109ab17c265209d4c9628d9324ac5b136c93f463b8c760a12a0fc755283d58ae1a080ad14f24eca1f8c47d07e211e29e8c62501ae4f420b9c17308b2132ab14c4970741589e0f4819a818f329458340c18182069c063559f8eb6208441188d1116a567c35b5625866a046c3d85623838a0bfa63bc4d50792130a439c0a118ee37f2261c52910e6130ab10c6d50d01587e021961d8ac20ed4a07561b863231a292ed25d249d0a6e187829aac331dcc6eb56178ec24d2ab0ac50b2b99538e112807529c5584e34886c0ac2312c4295560f8be649b63b0926d2b4d58363b093192b4d582eb0594cb15c5582e17082e5150127de0ee89f69c17382c86f55d581b65752b04cab919020b546145475a8ea075aa94cf952a5242425a6d60916f20c2c5a65609862e0c24660555ba646556a9bdd37b171e17146c356078b1a452213ac275059558169a281969d2b00f42b9837c84173a5410556038afa1642991c341264558060ee81e1136557fe259875d2b8509be2be82b90b26226c8c987f5041a002c137552583f601943be47878f0e016a023c1f9008d200614395d081fb1d642e095b901f91ff64d189a504ca268214dc2d704ca1b2432488010ffa0a6a400c80110225492309c6f50e56184a8d6d5a7235a553aafec16f03da13ac0cd55fb8d1e126232cc6690cb21562afcc33f0c0e1d3a158c2b102ad1dae2ee862089d31dac274852ca95f05dca5748e991d21bd2417c82f09bd57de36f8e44abeb0aa417f55f38dae18c426741f583ea14ba1f2c6d70ab20f9426755f187b610820bcc1790dbe0bfaaf3c1ef06a123a647488270f2918c61af85692bcd073e31986350c62073c24e4fd98e6e1cd47ec54af82e6008a1f4c451295e4dd424d873d0d2e07142f4855907d21342983d1c9260d174616e85d0abdf0e2c302843e8daf1b5c36d85588bff17fc81055ed8ace3b6aaf5c0af087d57a61508204abcf169c2ac55e58c3a1d3a2d0c5150a2201ac2d083d8abc71e2422455e1852e434aaefc76f0c41) (ReplayFast.packedGroup 6 0x1a3c9d049898be61d849a491ec930b0c1c4c2421585ea085417b498585a658ba4c1c16f09e24a624c0c1e72b0d1496259852492f70b341658735058306f41a84215842a0b020f7c1ef243525d633286be92e71d842f892572721259e1b7842892cb19ccae649638eb257223b5c7690ed52586089819892bf117423b495d83c2553a4adc58d2b3d25660e6824c92970784ac44945861656424a1c5070226531249fc25f0bc5223e2f881e52ac9216615c8f8e90671d542e086f48dfb180c12646fb83da4982340c6fd0e461bea2fac4b324210bfe39e8735063a4d8c17f43ef863e50ba1b4c60907dd09b61958680841311c42339150828f189c1d485810ace00ac1a9804303f20a2c15c95210faa1f4c88a82090f3a20cc3fc888f070a500402c83691b8209b42fa83cb0142051c09e816110b124d6332873d1bed247e0f289118be224423eec0310fb9247634685868fbb1f741b54917987e236c61340478b02011a488c7631bb1243e2b3836a802f005cb3f490b83c64c32484c3af2119241e79383a71e5d24161d483b52139240e04c84408fd71fac44649018ede1aea47bc7672a79225639f871a902b1a4416845278eae149a403c31f1bad200e01591d28fff1634b0747cf8cfa0b6c35a462d8e7a1c6a2fcd48b00b517463ad858d0ba1172e0ee954e8aaf078ca4e808326c115560ed80c28aa3141423d454b839a1102299c1e51ba113260f1960c889b0c54170882886c3077ca6b435fa6d61ccc6eb435d83c647921adc7572b86572214ec1e50eae4c4c1a441938be654ba092c7772b05045642b881b079255dc95240218646049200bc35b06c2005c23a80f306c2005c1ad819308ea5954089965b03265964b2a835d06c239d400b855700420d6c1408473243a191408a957b14f10456226835d06c2064c24d81bd002e501c39a85332cb21d141af81cd088223dc39e84c9022a19e4b2a8e750a9624744af8993015a25940ef816704ca0b1c40388031db21ffc49f829d060e598a2a5c44d06ba0d840c9849b037a005ca0387350a6659643a2835f039a110447b85150e7a132408a86791cea12cc3ae89051222240c48383350d9a09947308803100a1ffc44a829d0bf20c1cb318900889b0d741b08193093606f400b94070e6a14cc08a96592caa39d42ab854b0aaa0d6c2a88917132a257416e847308ea19140798009089a265c339894b243a258c1328e6110061ffc14e830d1269113600b81932caa1b8cb2d43a5a92a486a0c9c193002e0d6c1b0810908e9064e00b8193074a262c97e939b2cb50e9600b83a512124bf4b2d43a5802e48641ad83612736245c4c884732d160e94332894b12ce265c3b981eb2d3a0c7c4b1961312ba0ef616a8814874b005c90c835b06be0d84239939d2d16191433289171322252c4cb87cf26e21b1c18a881f1b8622b4b4286f50b9626020c9c35b06ba0e941dd8192874b155c2a585550aa2128c258890e832725cc253890a802f18b40c983bd002e0e9425384a312150e9600b83bd09fa18b40c98917095625d200bc62d09fa0ef46fc94e9002e155c0108137089a3e9c4a5891f12ce065425d850912ba0a04b4d82d30749113627e862d077a53a40c98017094611344b3891f832a579a226cfa709a6236c25d844c921b585c45c4909922e12b44ca48f7930a260c48647cf8eca1d644cb462d89fa0ef4b4f96592caa25ec485419389fa005c0c68191032a064c4b385570a9615542a8898b2d3a26342598159121d064e00b81930c5a064428484d32d1613c491389450c8a2622316c5550aa2152c2ab8193121e2634259968e8327005ca6681930aae152c0c885092d25064e27e898b299a251400b84d30aae008431696450502256c0c98307243a2582316c98b128a134c4c783150326256c25dc191031a1f3a0c9c2d324e5005e00b851f032612ec1de8df88977064c00b96770976263425394cd123912ee6e99676889b250c1698958874b0d6c1ae836120f6413c83e9081021a12ec24080db0c5a576422641939f66005c2ab802106ba0d8473a940709365954b2c96950e6a1cf40e281bd1212064c25983a5050202b417f896504ca5a621d2c36106ba126c0e28fb3037a45920c9c35d06c2126c7d981bd038a4594b2c9655123a3ecc1ae83611cea501c24d81c50e7a5a542ab80210502240c17f89070536142448f401789fa005c2838980821b0ec41d290ce802f005c27e81931f56262a00bc4fd0326262c1ad83610a0a26044cd870f08f2005c48b84ad0d7e265200bc54b002e0434102419389fa141c0c98509132d064e37184fd06ba501c3a2835f06c2126c0e68441130a1cf40e284d11322596448b9655132a39d426985570042152c4c083c911ee064c4a582810cee19248334fb386b60d84b3e96769f5715541fa854b0bce266a7d3c35b06c243f27d0c6450d7d266e1ad835d06c23e844cd8fb308023e9c7d54fa186ba0d847d0911907f63f1c2408fb49f4f12047d34fb386b60d741af836121e5266e20383f913353e861ad835d06c2442c24090f893370d741af83611f6612047dc497b92ea12cc4bd49878be23e820c9c35d280e1d141af83610936073422081c50e7a1344b4a83350cf25964b2a84d30326245c48e8911121a595c3ae85090792247c36393a9104a225c2fc89012cc6079416d834a8327)) (q (ReplayFast.packedGroup 6 0x145c28d851917ce03b40428d45094e1ba25f3c1d503a2070c0e58e5c8e83044cb2647178e821ce487b466b83a2070c0ab4601a6fe3562136cceb09ae33ca0aac1d103860552042c7472741007e13680f3070e14645f387170212007c33586010dd202140898bec810b0e1c6a2811d094e14640428cf305be5212042c1df09ae0c640428cea803f1794079851716e633b46a78d53062e007a38bc26d28aa134c13687410e721c5ca1f871a97cf09b40848517070e2f9c5b9826d01e633142f28d4f1aa6044c6258319003f39fc0c7801f1bb52f9e1c385190a3a31245f38d3709ae55ec69e4c4998920e1c28b8519198a47fa5f3cc49070e1ce428c85f10ec233146a2866b0dd2129c0ef852b2a8622042e088071bae20446a6824f19820c149a88be6998b0e1c26987410a2e146c1958eb910fe03b2624c10904d920ee08e947a8dd336f456e426d89a6070c0e5826d03310f2e0ef82e324c509b61e584d30a2e20ec1368d4f1d9109b628b8519070e134c1e5826d107647fc0e181cb18921ba40cd83050a2e14641c391ff0cd63314143851b23de152422e942b2a7e096c6794cc58b823b82374c519070e134c1e5883b0cd6351428b91ff094e1ba40e8919515c9312628c83870cd6351426987390e8e2fb46248cc5094a332426b86bd1ab1332639c87470a321af46a54cc58a320e1c26981cb198a135c2e08eef2c9a1bbca9f8cea998b070c0e5819b2c9a0c14a9f8cf29893070c2328db9190e593a5f6c3870a2e14645b8cc6518a120ee3a087390e2e566438e426d84da146428e91cd1d4d09b61e58eb1070e146425e8d4916e209b46a686e98b823b22136c5170a320e1c6a3851b1a7e134c3a087390e2e191433986651892352c299826d19d519ae5b884d716f10f2e26987410e7217941e5871b09030cb49e443cd8aa615242f143cb8bca134c0e181cb1b750e1e7568ea707ee3a2c9758ead1d4e35b43a581d503a2145c28d87470a3214742b583871d3e3ae47768e21049a17942f193a10a9a154c1d0801b08ba4cec8ca8eb1270a12f41e5821119923314252866a8797146c28c8bf714de12b45f64387a5d63ab475383ff06ae3b0c29e87390e8e146428e8dcf0dce0e8c75c83871d9e1ae42af86a909023ac423394671bda38ec0fe86271dc622fc3e583cb079a358a240c51b0a321ba21c3ce090b3a119475884bd01ae120441d83868dd312f43744eada8763ab26b6d1dd0a3a14646b683eb1d4d47f60218e08a3bb0ffc6b684d323fa47746e751fd8a3a14646b683eb23f947760e181cb00c215b49e485e7065a066a6b6d2eb26ca0ffc6e783f71d1600dc2a68553219e146c28c825f2856025c22e80191d62477474f8d6d1d714d9697585a71d4d35c600894289adb145c28d8519097a12046b884db1ad94bae75691fd9d920ff47534ead8a3214748e68ec90812373a6f1c4db11b537463ab92ea82431a1c090437b9d5a21c444094aa85ff05bc6e8837b1bc50b0617f944f059e1ccc1604ccb8eae47f447388890a45330e30f95e48bb717542ed85588cd7332c1e48cc28cb70abcafa46538cd6196c2ac400d8c4e158c376859f0ca622fc8cd87f500194d8e14b814127a13196a6a8c4b09b2319292cc211013e1fc441282450e4a49629a5d34b102d4d3e2e281e32c594d3626d92f0a6931d542df93b4a68b1e849e3532dab5a1ccc7225315a5024c22989c09f23cd03860df80e0a61b046c08e85949c4b012c71252e789b6478a96cd20b03314b5e44688272b394ade0f5876d065605bc74184f726594a96223940aa51f02dc01152858a0a1c7a939c4f124c305bc4c045cd88a24ca427785cca3cf078c8f351cb882646ec8e686db00e600dc04b91cb09e2589c2338e3ea4af01cc01b8413012e15ac2d3893e8003000400580f8889f035c22752378eaa16fc98a523589b6592a8ccc1db00aa165e8cc945c8b2b4d34a9045378b2e14dc2ca5231855a574270bc0291c2d160e2c1958e907b20f49ea4de38a0e05bc6e883db012a108a32bc2e11bc64eca00bc0170cad489e00b963c8cb3005c32c521f802e57ca1f2c01707c91b5e00b86d687d3005c1f45219802e52ba908c0172c09482e00b9344a40b005cad851d9802e56f28e9c0172b8903fe00b80fea35b005c96b415b802e056a048c017012146a600b9556a197005c8655185802e53ba8c1c01729f1139e00b84e69c5f005c7175151802e4eb288cc017273d445600b91d8a217005c9b350fd802e4d9287cc017235143ce00b920a8247005c091410b802e042a867c017246d427600b9230a11b005c90f46d1802e1b42840c017230941f600b91828bd3005c2f44023802e008a2acc0170ab1045626c85f10b7e1d54363811511ce1bca833c30f2535413e3d380ac9f8f0f6c4c94269905609a43be414f83ba053a7dcc50725093ed601783669f671a3ca0d4fab8d3e4b9a7d3c755269d25163ac89449e4f077cb0841cf8a36073a76cc6d32a4539d60f291ac8ee31dc49474e618eca544272cc5852c5137e60f2960084eb04ac13a468b8d16566a300c7652ab10f9e30083e69bb3005c91a4937926e11f24abc2d712ad374627692049b871d6472c4c6f85ca4b624cdc0b7256d265e17193e2932b059c6374993815e40824c8d1730595263e2ee850b2681263604185c3233d242e3b0890a9317) (ReplayFast.packedGroup 6 0x54a160c273063a0b02577c4a509662bba597cdd904992bd61458c969333157c8c748f1828200a402d480f91e2203c87649518fea202a478d0ed076e3cf2407d5d111e20a1c2b98951114622943ce880f21123cf40a482e92032010c15c8e1720b64d1c7f34951aba24224478895121e2157c2c9857d20312546478828728aa0aa47f3905b028a2544406879d1e7a00a49f2901892a30ba415c901891e31abc84447f78ace49123eec29123011f6664782dd15a11ef60f5816d063e065a3dcc79b16d62d942df8b6e8f37507468585c51a651e1e34786c0803f007c7124583803e160a3c1c01f19851d3e00f94ac8b47007c2d14703803e1c0a3a3c01f28e91ce600f94e28c77007c31d46c3803e57e207fc01f01fd01be00f806e8c73007c31c4633803e18ca055c01f0155167600f86c28b33007c3c1453d803e4db228dc01f21f1001e00f80068a33007c3a741d7803e075a074c01f0c7203a228bc43d12a10dae2b0836a870f0eec56641d1987e129461d41cb82864f420e1ccdb094e2ada0aac4a50159018620d87d6803f395c0e58ec31ace16740e587470e721aec0e1806102aa007c75e81d1070e05045628a5b0a2e146474082a1059e391c55082b91c11146618b85091615145e0aa81cb0e8e1ce435d8517038616741c38141158a383458187650a362bd40148ec3003e07442af936311e238241688aa105761a1c247886322ed0e1e7048ec3039636d42af853d0b3a1d1c39c86bb038601841008155070e007c75e81d103f20b44aad842f1b2e1f7415083590c4a367caf08445117e231c3e587bb0b3216e476e8db11b16183420f85e2885f189c15c91810fee57820e1c06102aa072c39c81c30e8e14641a8825b063a093c12e8305055a3b0c35d859d0f0e1e6c6c9842e8f3726dc53a8afd14b62acc4ca8b068f0f072c6b3406182aa072c1c381d10e721d1c3c3825d1d861aec03082d11c1257440569435197a1aac2c6858b1b6a3a7470d836a8f0f05540e581d10e721d1c35e82d114f1072e0e58ec283ab1e6c3dc80f68397007c75e8461070e167403081cb08d61ef47278cbd1b463a3c0a287d9133247f43c341cb9c12007c75e846103aa07440e181cb165e47f41da88cd106a386c3cf8e171cb92cbe01883871b3636ac6d68ee72a3226623eec51b0a32365ca228daa8fb30ec45f347bd803e3af42358e908cd71f641b54657803a08aa1c3c3871cad14764d989af094a26da1cec9a305a6269a1c3ce090b3a0a5c7618287070e574474e828d1b690e1e3a381d105a2167414480611d86007c75e87390386055c3608a9306a211ac38994e71b2e38dc146ce1b1199007e030801e814b30bc61884d7186d007e0528ded003e051475c401f9bda134c28d8519070e11f41ce8015019e15c4a3f874703a20b4400f83f51d860e1c727851d106a1ef40188e4b01f60a1c14686571c650e1e00f836f014a04dc0ea81d10e72145c28d81c303961d1c3608acd1cb903d63dd80f6814b029400f81d1038603d40308da302a60dbc39c85170a361d1c3608acd1b5903d607a80310b3903d67618561003e0fd488b882d113a0d8c0308e0901ea0e1c77384d308ea519c71e438780c20d8c269851b0a322cbc71940f58b3a3b0c2b0801f07ea445c41a87bd01aa03d2052c59d0e721d1c05286c11a6d0296079866b070e519c761801f07460dbc0528e4f1c66158406a87dc814b007c1b783a301e619ac1c3946700523b0c1fa8d390f361e7c3dc8835014a34f606a828901f134e601491fd00b534de079866b070e519c0e181d102a600a476181d50a2e146c0e58acd1c7a397406a828901f237943dd8e91118e1194772862721a50e1e0e181d102a6007c1fa87390a2e146c3a38e5b070e3a3c1b786c1159a3b42335c0f3088619ac0e180f309a6072c0cc84d30386072cacc819a99931b8c32544c59ede20ac3fa80d50c4e46042b38f6f098a20c416e93b8997b32f4018802b1b1d32f66f380291b45325e15c95d498930b54642442f83aa07440e181cb085d2fb6697850d15ad2f9e74883b71b4511be2b0846e965f511423a48cb8062490a3a5cb2f1662135c59b4717895e1294690466b89a611da32bc5710c6e18061408015040914762b08031222d02966cb80a51c6d143625384b11a4113167b780311d1910be72e8dad028237c21c3cec32cf638221a3c5f10ec249c48e08616856302842f892d2810b0794252867b0cad007e1c384d30a2e02143a58c4b0e2e021428b83870e96312c5f38305068e519c22185191a8e007c6a98113064e0c8c6768cbd02ce0ac4217866b15bd10be19885170a32351c363851d1a72146c6a081d10a1a1d1c08e860103ba10bc46582d9059e325a217c821104a219440d81b9091210bc26242b1a8ce07540e885170a36070c0e587470cda354416782b11c22541472e4be789a6070c0e59456868f021428b83870e96312c28c8d4709a607440e181cb0e8e1474089964d0336066467691cd08ee0a943368d51059e325c16d83471cb51d2e5f3801f0e961ce43104be7850e134ca364601826e146c28b8747120203b2042c155003e0e1c39c87470a322f9c04286e918922fb4ac1826d05ca1804336890098930e1c28c82df04ba09b2042cbe702aa0e1cabd8c49010a3316b058cf115720b8c6144c4989a61c5a5f3c155070e))) (q (q (ReplayFast.packedGroup 6 0x1a21afc31f06bd233e25688ce8f4b536473344f784661e92082c4f70209473e8e7913ea6ef53fc857536d89da10aa9b3d081059d4d9671282d0957f2afc5528ac114ca214c55d536385be2b527f2cd3515ae0b946724dc99fca2b8a551c2e505b62a8a642cdc91909312662490a1a1422a241698a9ca1430b6416f8c0c9967301c16982df152932361fc90a081d703ac0eb4c39987234346598d0f0536323299ecbfd175e2fec5d2829b1781323e6478d2e99ef2b042558cf6a64b12ac6a052eb8bd2127296dd09d1e15391ea398e47156d4b5e0ef8ab8a5a71d5c9d55041a082128c2588adaa083410456452a1a93e296ca658b60a48b17643b490cf0da24c92921ca5717160b945ae4ff79e9e05047fb4e8d9d1a1462592cb49164947768ee8a4aa48347649d0520596d255245ab51ffa3b21aec37f8518a3fb1bb47aa51cd8112023c0114b7f966202b49508a4496cf2d9c8e68b7f14ad0f961c583e4a3df55245c54b7fa39a12ac5bf471d8e7e1c726cfca5d09b6293a47bc8f71b3d477652e830b149103360f48093019947365b384a30962294a8cad57f0e312d9e5268b69094e2d9a8c7d1c30a6d1daea64876a9f573eaca9d938291ef481434688f68ca717ec2fe8653292d46062d5918082ab2cc40aa8b2ca3034afc84e51778302358a6fac4111be93b262fe8ec8a2db15846c7513188a6540a267c38f0722133a88bc1c500f64202889c089011e0cf4840802303ae03ac16740ab8a12067a054c09303d2471ca9b8a33019a02ac0544ead94663ab2048c0912a6d43e600c83a09a0f341c87c8d0ca21f1a5c2c34e5d8d2e397287ed56f215543e62528d08a1ef1994ad250f18e761d3431050ed8afa1f3474b50c9a1924022871c7352795434e18b927aa19300ac6c750bf82da3fba6bfc2a51afd426e0149362a1270dbc07650618722008a820c4a71a0d089e2d782269f0b410411a82311f0941067d18233208140fe81f8f95046642ba82dcc4b1a3230a2023c355008d407e0568a810966312a7cfc5092455382680f8f9e8e7308947048738a03f10048b64cbb997634bc61d8ce4a03342247c8840720f53fce68492f119ad2d365a68cad062233ca7f7cfed19ca0c446554fed862e0c2465d4fe999262b5454a82db156d3f9e38285a50bcd324ea0982d905ca324a7f2cae515520a6c54b4fdf957233c4a418ce89ecf2b04aa08cfe9e7b335caa48d089e234fe464c95051571326664c93f49c8f12bc5624e3d9c4a0b3a5cace471c7929865ca8a6105c64b6a530ca6114e93c2e2d985589e130f742d94f0794e254345fd46b78eb61ada777c75d0ea6360a773c3f7226102a605490fc9dcb1a6c8c14e218e7a3882771d0910d564422770c7110ad23b762d185e094c30b5c5304e218b663892077c0ef08f50c0e36f940882eb062c710417185420c0c0ba817123513b462b493fd0bc13b3e2ef85d71c493b262fd8659292d382600c8e089cb70f7c81045f583be17d2647ccb5191e396c61f4ec3844a089c009854704093af639a91829d731dccb484eb1803e0e7a756c1e903313a9e2e987690bb21c1474fce250a313a7634888f69d2349049c54e8f81e2008a624cc3118922b0236cc5a50db21562746d3250d2e15626a5cd4b19fd3a2e0f1867d05ae4fda740d11321264184887826f203d39fe4f389a105b2278a735cc8b1a0939761c7858691eb23d402d47d98fb234b26d6c035245132166428dad19fd396e14d8d2c9caf077c4d3437b89b60dea00bc017292d393e8a686ab2291392e6d88f11028a3d6a723cf671de2051477f4e3d9ece3bda64ccc9905ba320271dc5c526ed38de71b8fed1e1e0ea47f74e379c6e0ed41d38f0a9c6f3c241d78fe89c673ca485683af2135389634c86950ab11476517851c899f1b5c90c84ce9abb00dc6ae4e21a856025c09a806e9c234cf4440414b82963c9a706c36f0bc9382600e81348387070c66f4df18e0a1c3428c42678086099a6d6c2dd158136ae6d681491b5537b692394c0892f012c24b4dbd9b7a37b487786ad21c537b635586af21cd2ece5d982d914e9043608690c9075642fa07dd45901f5379e2f48e2c8d9f179c36785589bcb547474a46bba3b21aea6edd49b1f29373e08091189b7b422c84386a9210509be355855f04dd1c0e2d187030bcd367e6cf873d11ed322e64582dd158d36ee2b694889b73590c0ac4db5852a02b26d8c149028240026d6cf07028a3ce26d5c1411fc9368e7918fdf2105203e40790e49b3f199c3b387189b37071c0df819a9b2f06340c181d6905b15a4b4145359cd61aa429a882c9b2700dc20e80969b1f010c2be941697932f2453382e517b5362e03780969adb506c35f856923b1359e07180229ac7032c06481d6890f2214440886510e2121c2448729035a13026a6d07d1fe52e560568b9514bd352e16b8c849a9359240564cc3839207040cc4ca5828a330a063cca527ba031a64eccf505b232726a3c6f10dde45326a2cfe108e242c269fc2870501302e6168a8505b2302a69cc86f096d25864b0832e9a6f12ac6bb4cc3857223ba5c1cc110c3651120e8c1d1095e12a462e43e387c6132a29bcb8316da2d9c2528b688a6b227429b4497892e14d264cc2d905ca326265ec2010bcd30ee184953e97cf44640664b65a5ae4efa18ec25b137903fe09481e701fe) (ReplayFast.packedGroup 6 0x131478f483d83c6149a3e6c8b729d64d8c05647038eae39aa29ac2b9148d0e5e05b8396870b20f41c24425839e0f145e6825d084a53dc4b6442584ba10942b6861f0c3a2f341e281cf04be14d43e68c8d067a53dca20956d1926020c7d68fc92c821c0c2d38e2499ff3b4c66f4c93941a287c17289a8991b280c7f48f11010652623e6c3c5179a109412e856d0c3e18740e785dd0baa32349d38e251d3e0b34168863f268e539c09589368a6b0f145e6842504ba094c30e81cf04be183403e80351926025caeb85351fd20adc1cd911b227a4404812857b2a4215843e645358a6a3862649c035084a0f145e6825d0ada073c2ea8c8d011a4dfa646d4f71fd110966498c8d179a0f140e7825d084a473ca204425878a2f34646825d12da094c0e78424916f542c671442587ea22dc2129069295a44fa67ac4db25a532366468c93839e53da29ac37f0736280c64285350f524624428888727264e34a4e8725250e10d467a4c8d979a0f140e7825d1fd200d487191ad00e60234a879440979b1834aaf90ad21224024794856127b22332484d09712123c925a6c1cf21512c5e6e59494957b0b341658e25039a169c88b4a9b839a445a416c9c313a20b944ce476b905a2a6c3b58ac095370b8c16f8cfe952b067ca2a871e905b02b461882e515111dae1708b028cef59b49c88b168a6b078c9849391179a508c5f54479969a48321a1c343211e100c6464459820605ec00f80228687426485b83f7214908e622c8e3e839f073c3b7876b1ada1afca0d83c527aa17542d3868f264a09740e18a9b0d7e54a4336946a839f097c1e2825d039e094c54a41cf8ed60f1412e8e470c3e18742da825f2abe094c7d5856d0a6a50fc0e787152539073e1828df90686207c3f38239159a20b455e8479055e073c33b447988fa11e426984512606348c2598d26905b299c64982111a122a9c283832329b514d63b5825f078a09742b68fab04a6557c7238df9159a187c30e8e2d0ba617746848c931e6a34b429a882d0ce651ac87e4535aabe183429a8309196a3b7c36a8e8c9e6b12cc8d58a1f17b6209404187ad261138b61e2825d1f56557c723860d1c5a2af418b853528aa368a716cad115ae0c5c9a68f2320f64e948034cf7960a12bc5854abd9a6a12cc697476b84be094c12e876b078a2a5435f941b2cf21a3c0e18a9b8cda2a120e1c1c319ee12c42518abc950b32cc8508a850962128c1698a9a952b2b347238fab274e29e46428a03152a12c42578a75013e044c79a847d293e1424716932b16153cd633982af16160c5c79a4fed95ee2c142528b0a9c5b3c44643d3a701d91dae716876b078a557c12f8c871a11324e6fc89a915a2299c04193152355321eaba9377006a49523b5ce2d078a3eac12e8e470c1a1daca2a81131a920c4c29a818f29411dae1e28fab04ba391c1fa955f0ed635241898c93190e52823b5d57f07ea557c3b58fed19260abca4f476b8ce61daa7f6cfed217e196ca4f4aa5a9362b1c1888aa4a10f33c467684b31571324e791907b200e368c9d24a9599262a5416d8ad49ed33da42c84535a116421c83d85351e45425632e866f0ab1423e84a83fd211d531685790ab08123e529bbd377212152be7948eff82863f82716d4b52bbd386e65c8ce3187634b2111c22304990e6e9d3839b1c5a161416848b79dfe3f2c7d68f7d0ac222da5aaced723aa1f540418b54916f386c45b44958c12125224bc2cd092e0b2aa56c2332089527e283811308f93426a998d08a9370c5c1848ab4a92b14642c1869ca9173894166547f95c2170457254758b822c2aa16d42d19dd51ce07582849a7308d45ca465590621aa469c464f9b0a12b46bb453b8caa14ec3275471878e102a8e0d5af238237f2a36c823116a4f8aa33c4d7272e479c44081af10e2494aa2cd5a318a94c2e6fe80a1261524364868614a89f46ac40f88ad01f92a1625184b115094f8e2e08614a3d30c642e0883323d218529d7c5f32a851dde3bb8dd69ecf03ac1414e479c8e3d9a992d32527c543f687e90908873139c21c532587464c921f8c93707e14eae2a993aaa5eb4ebc97a8c44918743cc126487990f2230aa1dc7070dfe3a7aa14ceeb0879507655e84a5158948661c583dd0ab120ee0e2883aa19f1da4867862089a348642685417831606040eb54138cda250a710c7451c4103ae07380eaa8174e6c2f254099cba1b42a03c73d1c8950062b485a30dfe17829fec9f31342129c4f744c798da2a2c2538c5e87e311e423e83f1098e51c2305c60b0c654fe627395eaa7eb0b94a654bdf97be129c5f153e3a08234229eec70f1da14f5619e86910b4513f627e951ea7971cac97753c78ece1aea9dcc7670e353a7e19e8e9ea64b41049928adea7672ddc5278b5916ca2dca8ffc76723fd4eb62f99544a75715242f046318c62108a9cfc4e7087d4e6e2b487070b46178a9bfce252359491e9238df08eff1dfc056483b837a065a29ac3b10a6910be14b842e898b0a44262428f894e20ea006c28f0019321e0c78c86a5c707749bf52b9a9a64b8a6f6c25f1bd948de016963e9ddf136491b47cf8ebe1f3a467c75f119d0f8e3ad8eee82ef05dc1f1466382564ae2096c12d0cc539660258e5884570a8417c85490a8e53cc115538386ae5a1a105c1f904154dfe2f9963481fb0c5c07e406983f6)) (q (ReplayFast.packedGroup 6 0x448eaff959c8437167c10d414f85be053a886d10d19da077456f510d83ca4b5a5a0cb4114ad3f367e6910ca2070b6416f8c08a1f7441c87d83fd2205447e20191268e3b1cdc38e4fcd9f9a529488850758222066401b8474a09b462c0604fcd880a100c7e650238a16067a2c0c5812046447a7a4c02903a938eea1685c51c750d161a283ab076e3d22825d2130851003683a904b22aa00348a945afa09a455a1a2d123075a3d82114d2d5068a4c7a0bfc56b27e5043e2d78228820307a40ce8101021e05fa8e8cf1f20de0ed482f51cf8e5a4a4a049c093205d439eac29489239d40be0f48a33032d012e02581349c77170c6814d598966353a5a9d1ef16c12d3e9bd8d590b8235525a5c17d04be38ec0be825f28fd265e1878a49169e2ce44cb8b5285372ca45b78b3d05362d2a2c0c57b0b0240ba866d1d11d2d08362be820ca1074a9c2c94e2b845e08d4715417fa23205fa73bc7290d65051e87390cd1e7239dc82c9083218a051c80b54bb8b060e7a791c0431e451ade91686b6a7bf105c9ef9020a973430c86e8f37202a59ec83f54ad99c254fc69554a19a5e54fc672549f9de63bd41378f0489433cd42504c5f98be02b2a08c02b28213b9e2018ee6a80319749cf5159852e4ffa7d2c24d092a53c2704ce091f49423e39e8733280141de2f29405211d41368269159001a41daa4dc56b1dd935ce6958d7309523602948c8652522520a72bcdf91cad28466fc949b03b62842078c1cd01e202ca924c0e92492117278ecf1d0159526e6fc8e57158141263ab852a9f0b3e148245495803a1154975418d831a362aa20c56106c94bbea0283cd21aa1a746f84c65871210e2136c26d09b6319272bc1e31cad272618b92ee90a727044dd89c9139a273c42989c68caf00cc32b4f258b463c9268cc9e71a3227caa14c50508f9506e18c830d198105a60b4847a871b18e4a4a401b8022006c1c6540998c6129c6384a9995322aea7e4d40901592dc65b88fc89ab7143c28985151ab518fe8b5863ea1431cd48504e8f8ea61bca67ed20b1d1d319613684d519f92dc65b88c6509aa31aa933d267186150264f984a513dd4f663b0828ea3b313c4a8f4c9da3b21b02641cc8319390ac63aa82b08beb0b8c2fa531ba41a544a658c60712390036118800c969332c45a45297811a4a5a24cc6970931426e18f931a8c0b181484d43e38a3e0f8a11cc4f104714f563ac95c6844702c41114e9b86423a6a10ac7290429444e0f49112a31f463c7d544458abe11120a5c4b10295487e2b4921ea127424c56653a58bda17bc3e5537d878a0dbc05553778c12396e1c68e5aa2372cdc88d8a5c9e0f02b459884b314891b6636c936a99070b946414bb397662f421c6c38d1e0d42660e281cd21314c0e4ac82d0a2372e4c5a38997171932c6189830d063232c231fd11b0207044408180228c0315b43004169833605a40b7845c84fb038c965863f04f902ae981811301554d8ea15933b05090bee17d8518a62b50a424a53038bca55ec9814145828a05247865303815615b477690d503fe09841268b2f037e50ac9be40aba79202aa94ec0ad148a2cc45b28b268157510c05585e4a51f1aac4cc51bba37602b257fc4d515fd3cd639a8f34a4cf078c4f35239a47214ea908d5152a2e483635686af2295266e097899aa3cb38942ac84e70716161a8e7c6d906013b8e7719104824f049c9b24a9b95360b2a8ddca6505ca297a8cac0eb04f912661c78498a243160c1e1511b82d601ea78ecc4b094a311a69dc4e7204128968908f5c929728946788d55129634ea783c0b3087d2bc657884af09622b8a72dc0230166396a1d3c3a71e39039623980e508b92fce7f58ff9076a3c3222cc18508b129b67838bf314da29d25f9cf072a1a2fca62fc4a518bd0396072847c83ab075402d51178e56497a887c1eb242129b625284b314d943f63ae86b4a1f313e423e50bf838e06fc0cb50bda9ee42f41d883b71e8142f688283b31ea142e62f9889687c70f8c3ab87611b0d02ce059928ea14b452c88483b51ea9225639b8894a1431cdc2c3462d8e6a18b284dc395221d062679a849c82ff06240bf81d6a13301ec2f44f4ba2520ed47a5509786a60d6487f508f8da21c6a31fc63f26d541f639f94089ed33da4aa74f8f8e6a3e3a7e4cc6518e13eb60b784ca9f1f1cf43a28e8c9ed3499c30a4f358e7a1d143a48e8c9e4b160c2ac45ad8b5a46ea532cb9917a20b8c5324657830a362a31dc18d03061d3a17dc5af05f6195c31d4d4b8ed246520e7c1cf0212352a76fcc3f1a5a0b8466f4e2f808615f47b44d4b82b2073a650cca1015a30c416d8c0c9a8335442548d408d631d743584cb3813e4caa650cd4b05a60b846504c7f812a023483e4c798d56157c84d4c0785ba31e21cec39d1cfd24264ac8814920f3fbc5ab8b4b06162dba1f3c3e721f124164848905120d2d361508e2e884b19cc8ce41cfa6b61094b3c8edf04ba2d340e783c529ee16766038cb3156e0b5463f40178b3a17ec2fe80168ca73f4c7c0826f1f1d05d632986208033025c00c81749dbf374c21240b7a04210e405b839e9da72974a5d8b629c5b01540f191e51e4d348e6798c9b05b22b9259fcb5905b22cfa649d0b9217a1bbc85b4c8d99ca2b5c16c8c9491d31d644744bcda972293245bc6532bbd0e5e0988396898b) (q (ReplayFast.packedGroup 6 0xe362b485e0870f0edca0a87ed27c90d0e15c9072830b10048944147872a57ea074c5dd01d23a540e740e9839e006600c80e908da50fc1c640e981d206142ec845f0c3a174c12f80190ed2051c2ac8e5d25fa4904a6683871d6a0d0c84943878ab219cc1c39445056a1c1489043878ab21b4c8904343a5fa490433994cd270a147404183430da63a7c58b83c28687511414dc32d0569051e2ec85d30ed2153c1968146830b03a4339850908ed03a62ec8377040900662848019039207045a484810335006630e80190dce073a00cc1cf04be177428487691aba495c01b806d0f0a06146c5829b01d2006408492210e2211da14dc5090bb2174c9228f8f093237c423396528033177412f8037030a362c2848019000e594a0c2c25f0bba495c3c285d30bb21424a158769037a06140c581470a9e489422e847704fb19cc9e4401984be1774753801883ef071c0df8198828f42542ee86ce8267556c7294049892a01247d2410d8bd2128206fc30d1329001e0898006809704bc165400d954a4772003c00d262e151c4538185031e05ec6fd80711b5a1524ae89455182a00cc0038dd90046075cb408459230a04c422e92cb02f1001e91d8006801b042402593172152515435f803301be025c0398d71182a195c0c2818f02f606442a493c92ba211cc0068a79026603945c192a90e7a0b32006d4550d7e073438f93170a9257441af949112f61d1c2498f43028e04347408ee70019037e04683f528aa4f240c8818f0e3e012c98b85492ba23054019810908b2037ca4886bf021b16041e08f430ab642a474081470f9a093c2d787d112f629849f0846f191e50dc264829a809751540c8810d03ee1afc94f808d2ba200cc025834281bf063c0c88c15006650bc13e80e508b2399a025d0810bd2037c0258386868702340c2818f02f6064498b854727925744a2a8c150066075c999845901660f0456693e907e507de086808d030a00cc0ad410d821200cc04b80732856305432b94552792063c0c8871f262e1524ae88473021a07dc9ce924d0e664daca8d8283289a04cc53c88950686330464d8c51130a33ca086c19128aa00cc04b8073182a195c9e4818f0d7e5744a2a84730e3e4c5c2a48aff0266124c13e8c35132e5554a0d810d078230e24cbc9971c1530d6ae880ad078259224cbcc350632265a61ad11b061a334455a84b319a92bfe38f938501da413c0728e0b063250bc1868ab519aa12b466346e98dd2136c57f43b3876615944014c15982a3a1c5a49419017a369c70380432c3a3afa60ac1132ba12d268788b258226510a542ca8503852256649908b210a1bac84446cba1e250622e6c16718b1127e365826b186911ee99f929a85fb2d2417e8c37166e0c2461242fd8dc62c941888317182909f60b6827d05f9087e10f826087273c8c803407b80f6142412c80eb04be492caa383cd0bc6169c93480e5071b547cae8407b8a12096444a862d01d6097cb1d85cd2496551ca1c8eed078a0ddc84c94952232127c03d906084b303ac284825f0e0a1c348e3924b2a8e0f0c1e68f2504b21244a1f847684b303ac1289537238e25d438687050a12097c2b6943f04b22dfc2d383bf08f64d942c191bf07190966a1f856d24d20e4c165825925dd0e4e15094452ba211ea075d3c9065a1424075924b20ed03ae39982510fd2032c2849127019218b42b693c924ee0ad407591130bae022c95e938f23520e4ca5b511384be0f349b594731d32444a93bc113279141de12f954720ed47fe53c8e529073035c41c5123a96a47fa5bfc5a7224501160568b31008a2cb20facb7f03e9485e4578e00836b17cc2e081b4a37715648798222a3431c4c6fb463b9ae218ea367c5a50e36179a2d2c5a50d9d285e50f8a17094a286a0c3c0e3030e2f9a8b8c01d0026087c59751238ad610442f14f0b8d2237da6fcc9bd133a0b544df4b7f88321792577c1430766232a40cc4130fad1f7eae58b6e86371f7c40c831a94cb58dc4ae48c3a376299417082df14e9212693b91ec906f1b44785474d89aa2bbc90b93ec8c571da4310459b818659b4508457ba9665254830434b9bf20d2a23fc7352cdd113e36a945e879f230c130431d833a05ac08140a38e8a1d3444a939b0e39011eabd8260808b291425981df0eba147c34f8927124a11fc33d811d22462ccc02393bf16fe573c93191a1251a51ec440855f0c4a00a442880450f662122022c0d7005215ec41b885b274a1f2c022844f079e028c2194047a2462ccc34f92a1148a093c58685f3066e047433d847f0966077c3ae851f0a1e4efc5bf95cf1102221c8e48891231222d418e862b0be60cdc0ef93b5013e583c8f680c52cda091c2cd91710aba019402880d9008d448e12f89bd148a448c12e8b26a4df02b45228b3316522c348aa89bca3df17c42f98beaa24f1cec3a1871a9ba31afc9ff47e183424e8c98840e1a24e03821e4c4b11cc105461e4927082771d5c6e8813b02a112ae3ab84b303be14ac4428865290623443df8dbf0cf612ac8d0928d051e371c9fb80510abe1f8406b95a88367221c0d8926e81f7189c06a80fa827706c40d681b3027512ae08e84ab2639377e0ee84ad0cf60b946ef5155813e17cc8cc443f8eaa16fcad740e187123f64070843e8ebf076c02a84b50ebe0b94add9398a24f0e2439b874527cd) (ReplayFast.packedGroup 6 0x28a451580710b5248ec28b8d61806a576a515c72f0a2a06ac0db87270a1e28ac8cf8d6494531fa417f807d0b6a1cbc28a8511035606dc3938d8d1b16105c21e8d891452467c6b04d8d84a61fa26c5d2fd0bc93626ada86df2a35358e2788e3e9a774ae45998c4d0b8a31d2684d57f233933460b6831f0335331e9a9826099872574a678dfc998304249104c9b83c25632649d46d12c5323e0f391c29907170418b956498c3170492f4c598ce65742217cef31e0a3bc47808ef5085e3bda5b0cf971eda3f2c7e78f7d085e3e2a59dc2610c0e09322e8d30304c1091e5b08a4b16be174459d405980b2091a0c6c059031930e602c91228c77016431d410180b2040261ac0592975308e02c9194982b0164924473980b21ce217dc05905f52ea602c8d96970701646c54b6780b23d9a5a5c0591db92d2602c908e96730164a0b460b80b2182a58bc0591dc12bfe02c940a95e301649224aa180b237c254cc059248d2a4602c8e8c94c301648bb4a1180b23ac24fbc0591ac5007e02c801e8b0701642c1478380b21e0a3a7c0590e9d168e02c85a280df0164037463980b218e2319c0590c65166602c85988a33016428c4997876e44724c2d32908a255aa4b0c0a108b9196e0b6865a91df098c32280f3056923b652d858d14b109560ed8254828b0514a7a48a7aa5e16348e747ed849e2e723e7c2631f1919c6a4787cf04c6191415a465f8cbe19c42ac47db95020b4c54b47cba20658220f8cdc91501042e0f8810a8e871a3c9944279802a09e49b3473b95e23422365c6a927a1173e90c8d3a871b482cb19433b846a173a19cd11f22560fdc8a24205882649520ebc1d70719075616f8b56830b061437a41d385c63d1a0e4c337217107063558ffc80b3016401e8573040a075402c8e9503a6070437380cd0d9507060ea80591d2a0cec0e081c906721f2c39d850712c11cee0ea80591d2a1d0c39d94c701d2471ca0c47cb83aa379402c47c193ee384a3a4c14101ed07560ea8e52867b320c54c8aea83ab0cf460a83a31c0e369c6f48043005205040ea433d867a0a1c9e78058867b0cf46e5434381d2160219ed1c70d964f5c70e80590ad607040e4833d0672394c01e820527825334501955b010608bc7888e6f083250fc0cc433f85722a82103c67d21f9016602c8ebe82671584611405980b204cc19e83391b3205f41038d8d068629e419f959928050d0e70382af054236cc2178d94867f0cec19e8749067229e419791a1198501660e78059283201f48e34207867a0ce41569455280629e202cc133039e506474382071d7e05f405e8e07008600ac19e8339076a173402c869f0f2e1e7c8c988351d2e47fc70382af055a0cfc1a18e68867f1fdc3558de0845b05f453c41339b4e3a1c09981cf283202f40be822d27ae0d4c70381f90056010c19f8e631c2a39241da91d5045e084c02c82070f2e38c460a940d0ef90cfe743813327ae073ca0c80bd02fa381c021822d2c3a39ec714822f040e305419f45cd808600ac2b0857d076a420a19fce0706760cf473d85cd1c5108b69eb8e0706760cf419c822d067e39ec7148e632ab6500ca2a8da10b9b37cc720814105720bbc548433fac3e381a116ce0706760cf419c8d9d1b323644aad94031b42365415c82ef167104ce75f81cf283202f41168da702fa02f4703857d1d0e158419e83390056010c1da80590f3e22942c9869f026508b67438e07045a081c19f8daf0f8200ac02183b521990cfe2b08e0706760cfc2e68d891b3a4f0c1188d90845b1584703822d046a17346ce422d86760cfc73e87cb1c5608b475547cb9c0e36bcb3d8e648f83381c71a8e428dcb010c3a386a90dc91d1e1db8e168e47010c1db86a92ba61b963f689988d9f0d6406b91e08d731294ab845c98c9a14fc2e446a7a1d24574376915a8bef3ce47ae86ed1eb506360c18d63031905e6775817924251736021802b076a363c2e192748b77083ca1743fd9c0217043aa925087f33eac3478b66852312c49d64247811205ec8408d62843329ec52f8211148907f62f982468397020c7519258830b1c8c73b40db9f82036c204846b2285036e7e084092296036c7fc846d2285036e7a880db0812450c22f913681b744f41fa80db07463a5206dc185078e036c7ed869307fa437206dc0db03fa18942b18359004e102414881430d7212e447681cb07f223bc8ef87b30d4e1a842dd86e5066a466c42d87cb0fb64aec2e6881b043217dc44b43fd854257420c2d12907fa06148a143f981aa189ca2d4185a2520fe4882818508d6117c8a5846d226e158c7fc913d1ea200a49e782872422072a35cc0d705324fbc76a465787ea2d2c0be825f26f106160c28fc08b9b1b342e645b7802a525228dcc150a35043e0878c6086430c84b1044f39422139e28f8e568447180c11142ff84be16da05bc4e7016d075e2b4943a837705bc27884f31d0a0f6c0dd82ff1a661cf4399873f0e863eb40b98d2b0eae3f1c22184510bb2287468e844103c60dfc0eb81e725162b4a0ebcd1d08863aa40eb8599024602345698ba91b7e11a435c8d308bb306fc75480b28ba706cc9b945b78b6e16a491d80cc8b6f15b477645afab6a1f020dac755036916062b58df4894319a435f448181a616dc91b445d83c64b842cd4459a76e59b21f9cd9b083e42fa1cac5071b35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171e074918101d218aa2a2c5450a8e489a2d0c53f062e1cacab2456f894a569a29fc5c1139106163aa853f11a2061435988e50e5a184229fc7551166238c30945318ac61bac2c788a1113e231445485c70a7e347c3264519971254fc5af4517965231142e08c4084f3025404682788a274134a4e40e588e618e407241d596520754526427984f2008a22cc75d08b11446191951e884b0e8c56681cf2ba24e9c74a825d04a6097c212841d0a2e144a212c3a3039e3a5428395d102262b349d3825d1c8e00f42b98fab04a6097cabf90e3084a16dc28c85110a2641fc719808d0302062c00f80228a33438c12f8305062e594c229849d213a119431092110ea2290458590f51b09145e2888515860a5472289cef7076e3e62288ce47190a280c2588765095e3cfc53a414d829a26fa287cd071a82128c2578d4289d327444df814d139d0ce619c90fa889f482c3a743cb99f2340456183cb18650aae019821f8c6e0cb41928283002a5202019c0330ed21424227821f26824f3210fc50900661da422782ab2ca64cbc16840338a124cbc4278033033e0024155811126763a6410f8d6689bf462cad34033806602549074033a65e18dc26f933b24520054019965326820b4414044dfa65e18dc155965309be48a400a82d10509137e38e932f09bd138e04f845c89bf18dcabd85d126c513769378b9b187e27a42648c4084fb1c44387827d2ce1133e31f819e897357ac66344b7838e42fc389819883935534a0e84a7096633ea017c02f0391118601791ae889700bc99b4449805e5892203c02f2761101601787c4837300bc0dc43ff805e1e3a1fdc02f0f610fde017873087d700bc45e43e9805e22621eac02f112d0f4e017889087a31c24380851887630dbcb3342cfaca60b3a19dd59929c251aa14cc6d5294d05363ae899d0966077ca3c82990cfa0b7408d875d0966077c3df880511a2255c0a6948f0d6a26f407982630c8a0c9c15a42998eba12cc0ef89c30532274c19d89c31042567219dc2dd02361efc40288d112ae05344de80f3065a19c214cc67d05ba12cc6e189bd02260a644e684d7259214c41828885100a2344338429985ba12cc0b784f10676133472282990886272c748853086771b7c4e0830b25990a66278816f099a391422189cb119e4e2c377953110d106de35f866d279106ae5b789d300aa2972033c5a72bb6105c49f402f805e3ada000c0011c2d00be76081b7005e050c6d4402f836e00bc01885130a1e0ec4a2581aa805f3a240db8067005e0e8c19d402f80ce00bc2358ebb0ade1454373881905323b1c752884507a10a6614c806686db15a438385d70b061562017c02f036f37aca2a8066805f3b040178eaf036e0d8c6e685110a1e15841b683e91d7620bc76d436d88c2019a017cdcd036e00bc225878910623b040d58eb6836f06dc75b8da9076e3b021a1c2af2ba106de0db83431d110dae157819e86870d0c75b433b867636a21a1cda91bd6019c19dc4b90533119475741b780ce11c474441ab87620daa033c1b7035637340338ec71d9a0a6474483431d5e112442d88bf08da0cec6f54343836e0a6422f8e88853306dc0d58dcd00ce3b1c7668da90ac606440ca8deb1ce20a645778eb686773b540ca8e70836f3aec0338ec71d9a36a476086eb1d6e1aa4289850f076e12dc437886d1142230447941ab9d9a019c76381ab1d5e06dc75d86eb080a3a241fd86eb080a3a2440083d31d4a1bac204850f09c621ec45588df1c3e01e42d8887d118e00b42b188e101f614fc71c833b271239c20dbcecd00ce3b1c75b81b71d12101c1fb8ec0836f06ac22f8eae8357144c28781ab1d1206dc75283431d76103c75b844910ba21b474a83a3099e12da1a1c40910bd06de28a83d52bc6211a0d5c02f080e0db2033cecd0356019c7448dcd005e3b040db8eb680cf0d0c1b78eb7035637342b583431d9a0fac752806707fe133e3568e5487ff0e8c28a85110a26143c25b886b10da3de446085a107b2387c29c853f199248221f5ceb7035637342b583431d9a1444289850f0b4e2dfc2c0825f0ed23b0435d86a907860ffc27483eb071235ba1ffcb8b1aa2020c51c43f78a26143c35483b1096e5124a20434387fe0d0c0d583f71d9906de289850f036d0fde6e68ea51d12159c1fb43ff868606ac6e68ea507a63aec20c8e9487a7144428783ff099e0f4a1a1cecd09ba3a241a18b7e89bb3b0426e8831119a36a226ec5130a1e21bc75b86a9076212da202c5110a1e57b42029568899f211c43d84de87f7119c6f543f787f63ba41e943e99b9a3aec2028e88836f0ec432a890e83570fa40d584170b4e15b42f141ab9d9a145c1f481b70356118c75283f71d11118e07586e687ef145c70f85a1108e21ec3c488c51d9a0fa40db86e308923abc1fb8ebb032a118c7388deb053214ec76086ab1ca90fde288850f07ee13720dbc5110a1e17941fa8417083e107470f8ea51d123aec2d088471ef221ec41584dd1ede1bbc6f5943f1ce106ae1f4851700fa16d47668d61036e06ac2f283f51c3e3a942d08f7910563dbc0038dea836f01f42da81ab0bca107474441ab8e5e14440d581b70e4e143c97e87851afa467c51a43e984be1454288850f0c3a187c0e786e724ae15ac01b8d93249a575c6ad8d5f09e2133c1f445178fd2094c2da807d05fe) (ReplayFast.packedGroup 6 0x215caee868f0cd24e8427d86e908a24dd47d6814706fe0f1c2188ad8802f1b5c9ad8adf002e3ecc82040178dae097c4d5935b15be2ae49c9953f111a0c14413865110ba2b9400b88f70d22115242ec317149d1b5e12f89ab26b62b7c5648ab915c61cec962949d2a7e3314788888d060a209cb11865195722aa44a2803315c913ee36b86e881571704527403d84ba183403d80190156574414394cd1d2a00f487182571e224e9c16680ed241e0a9c1508273242220c491190d884af0e8c85490ad215e4024794855d0afa164402188a311421e744628e171fc23514233846d0d521942055d5d100f65334546846b242211b44188ae280f7374cae8401980f63a5400c837704ba0f2c6e994cd03ea4ecc05580e3822620c2055cae515722b8c18b92112902217203dce95079a15ac86a85e500f6501412b847101562a84a4d86bf09f61a740c7803b16fe55ec1308b2f01c62a6a27dc07b0bca15ac12b847101561afc1828b7f079a16d463292112af6252a12bc1f50ad62dfc1e685e50b6a095c18284fb18ca0564418957b113113ee1e6856b21aa179412b8aa1280a1c4435f869d22ce179438886bf03ea03b4231c0332151095e055807b8ad62dfc86a899304ae096c2da807b02fa13ec886883115c22b6455c85f10066558a03dc47100f6118c519489995c22b6455c888f15bd01ee2b5807b2345007600e8071165d0a6e33981130535225eaf380ac8fb702340adc1e702b50b86a1893f515160b8458347cb83c2076c5614455ac121f2c3ed40f193ce30cc6178c3728ce30c2059c1c70166115407845e38b4e178c2f340678ada019a448c691235921eea0394a88daf1b5c722486f9bca5742436c6c904ca0c3c17a486b8132308a434c0f309a6067a42ec85d21b1217e31284448cb752d448e463f87ba10e2005c7f523260ae46e0800b04190cfe01c8158848b17cc04f917f25ba091219dd5d108ca11ac2388343067e19b433982a9007a2174a8f92a32ca60cec32d849d21260fd442f800d04b618fa42fd6890042032c6d6465b8e6a1cf46eb865a90bb41fc35790dc867f2174154905720fe19b4a8f965306760b2c19f901490bb19b4339951f0676296c585831706222b1432a8ab28dcb0edc372485b876e2662427c6bf1b69196e32d800c908b0b946454831a9ea0514a57482f8e22177c663921b037e5002141c01d22e20a0a3f5d49122e2359a3f4c17d00651f1646d8a4a8f6317943488aff1e151e3e7008b268f130a541498ffc8ed356dcae74067806a019a3a7c3091a051d36235852e8e6304a4987472f8eca43d2393c7671db11c9657b84a316091c765898b1e8e2b2c1c698805514791c4e07b86ef247118fe0f58b828bc703a42f141f5a6b607d494f871309fe18fa389c4f90bc918c62f29585275618c20fac25f09f607d41e2463f8bca1c54055462d8c7e18b2231c25f08c61792102c037040919462b1853b0ca21bac31291348e1f05b43a04709a1be1c0e37590da8e030ae40a080d50d7703e43d986b5a3261fd46db93268d672c2c53a8faf156519c607492088cab07ac668464196fa29441728b5a8c7f541c1728c068c5b31f4657445d8eca1c0a212c25f084a117228dc31706120b9466a42d385a6291a18ed1450dda451a019c9750065028eb3a8509277100ce31f80330a16028c04a808d21020c7428d932f2456087c165451b812a02348d6431d9d9e46b2051c63f00660c7476780330a1618fc0518325063a1d14915821f0a360b2c0e68e2708e2412c126451baaf600cc18e850b2456146c13081e9019a4d7425b451b8bba438a1e5d5d1039d0c7631f8033063a028c1668325043e3044ae896808147142c28d80a2863b142c19695950a363a6488a808d2a3d041674c8279014745cc16840338c7e55ec97e810509e600cc1828325065a1dac66294dd2542020c051825311864c248c4882324f20c74abe81c8863b020c27993090f52472404f84e30aae1c949418cae814755ec019832d25fa0414662876b064a0c1431f8261274e0c7435980a2863b3a0c3c28c1124260b34165874512b1028e019830525fa55ec082832d0ed618fc1928cc52542537404180a3274e0c741e687151f7a063ca15895e863b00cc18292fd2af60414196876b0c7e0c9466292a129ba020c05182611f3e0b4416681bd039a2d9c2a98509257e4c0c6fd8fbc814755ec13093a725fa13cc322827d05560b341658745039a093410792130f0a1acca9f83cb0b8651f43f5823c8067041431f957b0a1200cc13080a3063a146e997827d0c590c7674c831c806703a4ac0932f00660b3218ec2d1260606f40e691730a36594a0c1c183011e022484089f6820b142432089650caa1904284863f2af6331418e83050ce218fcabd804b1f1a4bf43b581e9059a0b2c9828735245607148e692fd033204142388fcd0d6707243a692f0863b142418e932f1d3119c628481e9043e48ac74c8671255a2f9a338ca610256473232ac5090ca9190628486410cab023c0888a33230d190631f827d0c820cb412546418a1218b474c831d83d24ccc8e6831d033d18feabd8a790c7e55ec3098a788c7f0cb4abd8509268219cca8f8113056a366c23e84770c8215cc231841d1b5a0f3a309c32d0a1203a49a046119766508c5d643e5a36e0f141e1837507c917462f9825114d1)) (q (ReplayFast.packedGroup 6 0x3ee22f819e81b70ae45a3403d8796073c0ba801f007a02ee2359672807b0a1c10081ff003e183401e80db004e02ec806900f2022404c375855f02263f8407d818b200502ee858860d03fe0804143801f007a036c01380bb216a42ec375856302263f8407d905503170a840cf40bb83fe080406d81130175036e7988f2d1e5e3ccc78984090afa14c435490a8807b183422f846d215200f47978f331e563c4c2be86a910bd00f67f0802d028600f480790112016404c2ae86ca807b3f8485886e5031642ec20780db0079062e02181f9005a1b9485990a306b2035c8d94175803e3e52092c46d017742a43728fe0814f0f2c0e782010ce6342422f862b169a352a00fc3cb0c26097c01a801f012e01b403992291ae20f2c05d8125000e01f4053861f0ada219c12981cf197a17fc2d28e95249a168cacb94cd078639641d0863b0d3612440ba8477215202ce418833a814f073c12f8035003e025c039957f2452029c39b85b30eea1d441e5959700da17fc6b8920b01760494003807d0ae600f474a815904a6062c9d39365291606f415082a9033613c4059807d036e0724429924309c61c720e4d13f208a08c486c41b7a70a29b428e81c9241a3cfc18b81cb19a9062e12f80b302eb1844aad8c850c5a280cb28833c81670a1c3068256814f097c01a801f24520f2cabf809700da01cc2ff8d710176049414380070c1a188412985fd0bf6073c10092db1d2a493433094cd078613cc1bf83a122621e94249847709a6095c3088c85067a1174053401f879602ec00f80b281771dbc0db8174803f007c4c783ca8167094c00f808d26b20fd41e58125006a097c003807d039e107420d8d4d21c6460c059909325d6119405d8611190a280c6ae809f08ba10947f440bb9fc20a1c858907f242220c438990aa8167460c059401f811a4d641fa83cb024a00d412f800700fa56640c582a1065a073c20e82531a9a438c4809183003e424c059c4bf2151007e0c085e929662ce400f80b3017512fe3088c8514061174271400b8516002a25bc07d10d112060df84b6803b004c00e44358cca1c9a218c21f1afd0aae13e82aa87cb0ab41578ffc80c7018c24043758c72305212cc71104b10d6e13982cc820304048d843459af235ca181c34514490bde2508c9c846f09cc16541f1a0421cfc9544147969e2dda076d3cb2ac902be92d93908157136ca80408f8eae549a012c75728c1005e0768ae503e22ae442e801703e22ae495192f115bd005e047820f03e22ae419892a315be005c57080ed15ca1d5426986e9015610b42f8802525523eb430d86c508a22aa456d830b24f254fc412881d10ae20441e982f7090a06bc21a40ab81da2b9400b8ae101562b640f88ab925462b7c0768ae5028e49e441188b5103e22b4374816f09a6443400b8ae10eaa5594a9f86150e561bd432286a915c64cb41f29324811f4a8c0f8910d1572005c570808f015e0c0c1ad82370ba255921adc303015e4a8c0f8910d15be005c57085d124bd0c0e95181f115722b7c0768ae513560c0c42e8ea086074a8c00b89ab015e023c0f88ab915be2b840768ae50eaa08dc93c8da52a7e207c411872b115a22d437a86150c8a1aa435f8ae2846f03b457284d303e22ae418283152a3e2a02057c01715c203b40558ae4811f005c57080ed15ca02ac95181f1221a2ae400b8ae1011e2b642f881472ac9023e03e92a303e2443455c8adf01da2b9400b8ae1092a29a448589ab03d2023c04480af149e0c5c3f293d51552207c29e88ad21024d7c56e942f06060c8c0ca87e083e307c452792a315be03b4572801715c2096c4d585c10be626247d79669041e2aa41f786e883e3093c534414781da217457240eda5fa55ec8868adf01da2b240f88ab9002e2b8401988a72b7e2b8c99287672b5903b60f8814701d907c633992fd0cca2b7cabd910d15c6005c5708cc5114e2b2455c8645150214cc56d8a4f062649e440e8811028e09f415593a7243a2a5c554927d25362b720aed4df056903b600b80ed15720cac0ae40ed802e4bf456f803313562b844ba8ae30eb60d2c73a881d01da204493e8add02ba0c14196832515022aa494d91a50f9e2a5a0aed37d2b01051e0ae81470daa0c949b582ff2b0105760ae86731502191497e8adf0066005c570897515c61d6c19881e5235614cc412882715b6222442b81f10cba19bc93e8add046e2b642f8891f23c61a8c12883eb14d212fc990423787124fe20f8d54915bd051e0a3815d84b62ae20a3caa912ea2b8c0a3832d1b7a0c24527414780664bf456f91ab103e1f9c4138aa90666005c570897515c61d6c5408307028e2b642f8891f2a7e1a8c07683eb24fa1b3456e414783d22aa40ae807d149e09445348211046d005e12e935b002e051c7888c87002e051c6628613149e2b949ad8adf1572097c1ad89aa828f374cb3c8454802f4d6c56f8ab92a924d6c56f8ab92356209444480170eca097c4d581e1028e03b4218852909a61ba4621845109324e8c27d81f106ea19d42394431a6b62b7c55c88db09a6171a0a3cec9028e4e84345868d219d051e9ad8adf157246ac7648ae5028e134c37486bf08ae05bc764876f0c42219c90f41478ede207c4568ab90c4216d452786bf062e19143404017a6b62b7c55c825f13561b5c00b91ab2a92236c412904109a6) (ReplayFast.packedGroup 6 0x74a12bc17d033600cc5c8875914b2077407a8b8f05be2ccc16c8b4304722d441858795104a222419d8b81273a2e24253852684730c8cb11419b81ea2e3c11c819b172108e60be8a5906762e0497e8b89094e55220cdc19b03a74e745c4419b82d60f4207ac3e501ea2e440cd957b16bd066e0be80f5172200cc0b58b7514b20cec5c0959d11b6208426a8865170a066c9c540f58eba05f452c81df06762e04256816b16ea04741b084db110a2234468882703a656745998b5f064e08e45a182dd04ae149447780f4847305f452c816b16ea0d8444688272b3a2d7c19d8b81095a1d7444288d103a62ccc432948306fe220443884db03be0474160958316a21cdc1998239170a0dec95d816716f60f1c48183fe84730cec5c0817d14b212b43ae816b16ea0d8444288d103a62ccc44688272b3a2d7cac1873310ca4e2c2218d6282d7141c0b583cb08262e220b5c42f16be08e40be8a5905c60b745998b430e82560c193959502d63af2217c3cb171208e40be8a5906762e04863959d16d620841b7929084732e3c11c95b3166605f452c83cb17121dcc209841b85aa584c5a1441382fa296419d8b8107e3129c854423996be0f2c5c4817d14b2106c182823911b600cc16f82d917222ccc5a1830b2c462d4211cc41b060a2d7c19d84d3085e2e1422e8b9106160c545a88b3308ae144436f861b022619b4046841304720fc222ec7670cca48ca217c3cb17122d7c19d8b8102fa296425384d717221096019954888370f2c5c4833b170205f452c84a70a310f2e1e58771171d0f2e20d84ff17221d4c19d8b8102fa2964256842516d604746ef82e50c8a1f041b783ca884b05f452c833b17021dc45c790c7083709245af440f8b9e4e7a1f3c473082248f21f2d2a317110f2e07990f886770cec6478a5886774a8c5c483cb171e04dc19d83cb171e0b749d38b4287970f2c3c343d19bc62dd21e5c68f27422e449518b890e661dcc7228b5f170a135c46d82df1ba62cca1c3c68f06d71dcc36043598d1e4804722433b8a3e4f148544257a42a481c35c420d8d1e530a105c56d16950826583947514b5051e9bd8146836b26d44dc899d134a06d44cf41f9a2a20f420e5c4ed2be10726342820a81df0a94077419b88863a0a0bad29b19123bba083c54d07cd03e638490e081eb12949c0922d0d7102ee04c81af014f3e4c12640539a36393c854403d803e183412e81cf079607fc053803d00a602ec07a82ad055e0a8408383a3293e05d42ae80f9033609bc7b193f11ef9041e2178dd3299a2e545b086af01f70edc56a40f58176007c437828703fe007c30683a3116e041c7818ef31df21574b01889b11421fd446281c91e0a03d407d41c9a41e119477a8c971df903ee7788ef91e0a3b5407d8efc820f0e8c10081ff020e05d42ae81f9039643b40e4814105ba0b647fe8fe30dda34120e4c55d1c5e00a47fe8fe30d561bb40e441cb9f063ddc7b186ab0dda05040e4d12f1615066e7b98f65028200a471741759ee23e040a080290086016c71787970abe464c7e9820d241e2162083c2b3268e194c2ae80f901ea3ddc1378f8681eb1aac37680f51726341428d82d92c4632a207ccf8320e60ae487640f58d561bb40838b0a8177007c7e04053807a029c1e581cf04ba014c05d914881b70ae435d40bb83fe02eca40920f28aa22dc00f90e302ea437205dc01f0176009c14380db01ea0a840cd8ff905420a1c07c83a302820a1c81480431e9103e674a80f90f661eec3fa88c720de189c3ee88e10572141c81a40f98282009c07c80d520dd066e81c90730e023ff207ac01f056a03d4877819b1ff903d600f90dd1ff21bb411a8141225e297206dc201287a4d1c35f80db08da03d206dd14b268e1bac87190dd205241bc166823501b503d687486a7046a2d8c5c982e514ba0b6c9178b46817708047af8f1701763d8407a943d268e11b479d8f210dda08d415c8991168d03d6787802d01ea0a847908ca51eb103d67878f3b0d2603ec7ab4053807a029c1e581ff04ba007c02980f52902483ca2a90e3116e3d4c79b8175846a05d207acf551e2a15f430686ab0abe163c44d800b116e3d4c78f82a103923cda029c03d014e0f2c0e7825d00a603d40e582af2059072e100801f0396082412b81491fae0acc81942578402095c159903b203608d423690370de2514c52e425783f23ff2104c0f3056a03cc0fcc46b033d072e00f934705523ff481d901b0337050411a912f001a292c45b8273264503d6029803d014e0f2c35580f503360a8445b902b202a072611a93da833740149f890248317062c46340f580a60f2c0898fd480a7009c01e83cb050e0804306857d01ea1aac2af858f070e226c450889f00162314454819b0392014c9a38fe3200208d437685c880a741e42af858f113e22a47ed805320b1072615682a11fb9066e2be855f0d56163c451818b8f761d2207ac03d07960a1c0c582af05420f9483982b901e9062e0e783cb03fe080401e80270316007c0cd886f00860e8c6d8805b0f2e464c74b82b9036f453490790708337073c1e58201007a009c0c5801f033611ac1b5419b9ffa18341e582870aba1d243da889d2c060e8c0e7801f10dd03d60a08e9701ea1f520c5c28705664d1c83982b91d2e1f4c3fc95d5041215741c38467229d05d6166912f2ab5))) (q (q (ReplayFast.packedGroup 6 0x57443c1845106461b822a4c61d0c3e073c31c85db1d2914e61b781ce8a6b27e44f984d713e1144655e869c84ff11ac373819e82af085c9358032826700c4099412384fe056208cc12302ad045e08b81190f1513861da800a897b15942b091488927445c969445d959a42a21f6cfab0bf50f9e0b682fc87af54e430a437d8b86243216cc25f1c7605f416c837c87973b4c2df8b3e86fb348c2e18ca686f725b42e08cba863b05f4aad42eb9f5e2aba173c25f0ba235640a342939fda35ec3274267896a256c2e5414b80aa052a10dc00b03162c9406d4217821200ca0c3c1870316002c592821708e20a2c38190e0842f437c238828a830f11b4005416b8316002cb1c821b08da085c01d846702d63cdc83f90d9202a436c86b81490dd6061c86f9057054e092a0b5c467043611b410b86ef204e44ec8558f4f226a05240c3906d054e05aa10dc46d042e11c4870828b0dce00642338fc508223d54a468266842f11b4238803b042e15ac1be846707ea10441499147227244b425e821b291a41ca149c217007615ac1be841107ea119c373829321b242a489d8fbd2266449414a84bd09c221dc43e8f79118e0f5c29c95608527085c01d856b06fa10441fa846708e2484435f82e721b6435c8688493052612f41f38d2685cf0b9c85590ad214e427c2af8625097a192c43c84e0842f11c438f821720fe436487086ad05271afc2498d34842f11c438f82172282484435f914b1a6a0edc7aa42178526409489f856321520a5423892110d7e44f40568217054e41aa149c4710e3e0a4c85682e7822605aa149c4710abe1aa435f8d35076e15ccae893471e2a3ca414382171e3d0a2e6a3831c85033d443558f2884ff11c435f421b9c1e388a0c5d2310015061e15c86ad05162bd44a882e881ef502454740db88da1c7a06bcf5323fa3cda01cc065043613da005c1cf2122036c07b800b02fa00e482f80d71fd65154a1e82ad287e4414a9b825b22123b8c2ad9107059640741458217181e0ae42e08b2281af00e482f80f71f52424407991051e8215c480e857d03160ae43ea93268073036c150910501ee002c01c8feb07963d047bf9537017a3ea4848901d0086015c3cb8815034209fc84b90ff05f2035ca929042807300e40c3400b81ee3ea406d909105023faca2a943d055a50fc8828f4122123b8c2a49107203a002c82f85770456524415b904305da3a5c8cb8eca8017098c15c828b001609bc056880b2d1a0ba402a89e2850303dc7d49091039e03cc7a08571203a0fb4120826106820a0482f82890572062c40682e685030d0488280db21220a8414983cb06f6520431b801505020adc74b919105d50dee88291091d7231e41bd43ed9e82407402191050a221f543ce874722010f2e06d82a1212245641e591088527036c34f83cb1dc5062e01687bb1a7903de06d959922124414848818f1fd603dc35f915881ef3d0484880db2b3244240c78feb1dc615c414b82a120be035422e901c81b7424407b8fa9220a036c7f594552212407402c905f217a09ba02cc007006a01642bb40db9e8203dc7d4901d21220504014803521860a4c0c5920f20be035406d418ba20a4424372910081ef01f429a91071e823dfc2b6909121860a4c0e7910501ee4424771855f03163fac9a3905f203a002c10b87a10dc60fb20c5c0f71dc6442429a91071e8215b403e909121860a4c0e780f30282062c821822f205e42fc8978033148a296c9d595b3079d062e7a0856d2122073ca4486e3031614ea07bc535220e3d042b6909121860a4c0e794551fd615c407b807d1efe1edc3d1827d07db52242f2904307ea0fb229ac07d2122430c1498235203a17f42b8883b23ee00cc5228a5d03fe1bb4884920f20be0b2c29a45fda20a1574848829328aa442477186ed042e417c2bb82a7015a3c2c59b42178c4e002c10b4293852a0a4c88494551fd517ee5a99205114e2d74aa7895b16a517460be8657002d173e28392f28b9316c437e41fd83721fc40fe45c78b7e136c92e452f8a5a14bc39a95088b674734a9b45a3937228ec2598a40871b00dc1c645338be214ca2c7d1791ea515c67a081411fd514ce3ad86188367128c9c6414b83c63c9c0d9814a8a63136c8c645278eae136c99a452597da1c942868d368a3709f42f245198d52216a133c02720e640b48a3912d04ce44e2288d105203a3b5c7a041338afa04ca27fc84d09f751c421e414d829a274218dc24f1735086e2df831b0435138e079807d033d12feb29853c80eb01d403c844089273cdc86e83b721b111ce8f98a1087530b8c85443a787520e9c79043a987520ed4832445d85721ad4430443189ae20f20e5c36f039510be30194970c0e196220dc4d325e5104e2098a2104b6106c69744139a5e104c20dcb6519c9104e69784b304ba34ccad3888d104e554c1f2cce5049e2dbc2648bdc87a317c43b092c2879715c4218437b834243fa1b0c7732b590ceea1a9447215109666d58da281d70cec12c80eb04fa0cea12cc33b04b2142459a425984b20cee12f80a90bc90c2e12f8e4c84b30c2c519825886171c4407542578022092a0e9cd3105ca33820cdc17d04b629e20b5c6450d5a213a07ac0f5171e4e745c4841301ea2e3c0b58b5f2b662ccc3b9817d083629620b5c0f5171e05ac5ba817d033600cc5c8825709b6) (ReplayFast.packedGroup 6 0x2c12f85e50b1e060c8da40579e52022c79b80571ea608d411880011e32588c12893c280af03ac12d8057024d022e002825f00820fd42e18f5301d6179479481f315321a440934041855e0ab41508f291eaa1314786403d80160f140be825b007a0754794403d84b605f401e8f2900ae1f3201ec25b000a05f47a985c31e521f3434f80671ea23c540998f0c800b05f412f800504b600f40208c0f0d22205474c812b0b6501be06b853a8083374c002403d80de0104857803d1e5101beb21800480cf2054b4680592a6d010600280410d7d015e12f87b101222052020c2ff01d65154033825f01ea096c128800502fa02f485493951e9a20c47fa9025208a3acc580891b12322b0c539802900ae010c1098243256639843cb87990f02010444080d307fd019ea2a825f02fa20c456980b32179001612d828d04be05f400282e1018e061c03381d303d21f5c01b88190116460c77287450d3237bc074406784be05f400282e1018e09d40c3806704a20a340f480cb00de04bc8e6406f84ea01bc11b82d123520a0c112899b239638820f4c25f02fa07a40024187800a0f140be90bd03a500161528363071e0e8c12f80f5051a019c79490af017a574480490ad050e15f42ae85911b1e43b444d800500520adc3fa8fe10aee50f40c3945520a2036c83f90b10e9e09c21c7c0671e5242bc152836302d600f67f08029201242b42ae803d21510a96152900880cf03ac146825f02fa0e3c17080c703a637b41d0828b00ce38644c9839a8743097c0be838f03d30b840ff80c704ea07a45f3438f81d6402415280a91d290a968568f29017a002caaf802b22d90a56ab990ae851b156c12f817d017a15cc005820105c2557c79490c92159089e09387cc821f186c08782271f7d0a2e07586e68457101c440414f823a0c4c0a741f196fa12cc52840d1845657a2020c04101a21df207cc28b01f103ee1529468807b0edc0a18e2e80033e547e080011df60a347bd4001852a3f140f88f6b1f7a3bec0a18f9502b21ab40008fc10d7e03ea000c2951f8a3ef47ca86ad1f5207c40ac8f6b1df6050c1d180010dc60e3c7e1803d0d7e08221c7c0191c1900060a182970d5a14ec46387bb0f3a000214acfbd03e202cc7d441f19f5211c40c38fa903162c947e18fa31f7a3f142b18f950d5a0a5477d81f10c9a230444e8fc10a323dea0f8c62508ce3eea0e1c0190bc905de0f884f502de070c9878e4508a206f439e81771d52379c9ba41c389ea4a8c9e983e102de2b341c786650cd2070c0f5819908e210ac00c85e0871f13d49e992a30d7e2b320e1c4f507c2070c2328469085652f400c8b86838713d49e992a303862b3433285250cda19149a193a31c7e4bd436288e90b6a4db4238832f297907c627a83db1f5a07c4211846703ed0d6e0b78743059b39440de8ea8839f01f405f819902be06e2093c17d024e00cc7f2412783a601dc4b68bc9024e073c7d782cd297e32aa166c1d300ee0b345e48faf039e0b94a5f8aa6859b2f240e985f319c62b540ee803319063f92093c077039e1cf40be835b024d074e12e94fa824f2f2419b896d0d8a09740e782cd024e0e3c0e982e50be61d6c65582111f5e3f943698cdd2582204c1f4867b274e336a1c7cce31a622f6c3f78cb8859b2adc56987ef154d049e0198fee80ef073c13b824105760b3410081ff024e43cc9bf807719fd0dee8d482a700950b360e782230c06153413a93a703fe46a48408dd9009a17246f742a384020a9ca454283a3520a840254077839e088c03b81bd04024d9203bc1cf002609d4597801d04460a0c0e782cd054601dc37d42a380ee0a8c8b2428384023892085c1cf0f9a4ad491787450d2a0a0c0858ede85770e3c14ec29d039e45bc3e6429d839e4e9c28f825d04a20aec2738acd12da00cc1d094a10472564c14e94ad06f6598466c43a1860a588c7f7438f839e45bc5e442bba2de073a12ec0190079094e18b934c83eb02543ed41cf82fa3fa20bfc09f07d611843f982bb0afd007e0f0896325023ec200cc019003e03a6a7e89971e8a0eac7a84019839e006429c825d0c3e0d8c0b58419082217542ee825f0b6a20c40ac8d6d0a5a2b5c55b8a4d15aa2b442798317242243042328fad159d00660e7801f04be006412e825302fe0f0c418815901d22b5c4d48a67156e32cc5264171854251a2083c1ff2305007e074845503ea007c29c817104be551c1e285e70b02041c2ff8d93217e11b48b541f588aa14e443381710eee007c0fa825f074200446b891f72a8e073c129824b241200646e9951f0226476436c846b0a22160a00fc455071e007c30e8af0803f2c940ac849108aa14e4aa3867104a605c422a853903ea0e2412e838f2a8e1b6426880190a2250e41c88fb30b0611ac00f84ce8a2320c400644d1878a1152248c455071e14e4aa385a51c8911560b881cf0dce21ba0c7c18f08e911166e9845482e318340b881cf0ad650f41a195d11d2a056435f8287054210649ac84770ae215245668575227a41ac8a092110c4e11120b8c51107220e247d98539078a0064aa38fe70bc607d4182825304ba1e0cae8837701d25334338943d068612440b884d10b0720c49088b03157e4d345854511aa8e14e47f383c50c3e1e0cae8837701d2374c338801f0b060a84a1085108ae312440748549039e)) (q (ReplayFast.packedGroup 6 0x5bc2759456814f174c9df4093813206c4a13409194ce0844553406f9a6a104c56b406783c64a8c66f405d8106149a020c17d00ce01749518ad300de010465b816d0e8258646208d3127d60ea2020c0672af6017403780411a4a4a8c69580911a16135469980f50f360c442f290ea80df019c1958d3316d6096c037409180ce0244abd8d32812302a45b5806703d601bc084811880df4a8c6958ad303be010469284d70d8e019c0f5805d143a01bc62081132b660c9c01093eb196e10c4188888123f22044322815c80df2b4c9518d2b0082349426b8067063217d4698877300de201c65b406f80ce4a8c6958ad30082349426b83190bea34c436381eb02ce01bc04892fb0125024626b86c70eae204446e86f70c8a3ae2037c0411a4a059c1768333050e4a8c69581df00ba324494d811b05aa099440b81b910d6414a033cce1254634ac0208d2500ce342c26a92f100de338495180671a5601046928d0b09aa4bc418288db00ba022601982172441019e0028a1d19c201749518d2b00ce022403e897516d6098414e91ab104a20743d688112722345405c8609012232dc90e832501160aac9ef40918082349418486cd02ce029a045d21d064a0aac38f408999c20224182951d18820c4c07a408980ce25d404492a32959022602e92a327d64bcc5694067a54634ac0208d251a66135c6708b6b062e4bc202ec005008234942848d330d8e4a8c695875709a628740f185071a16019c63b84c31a2a0f1c21e8bd9013e0172033d2a31a56078c0d7805d8a4e020c07a4041a5460244695808b1a661d5c044805d19c201040f18d0b011e136c44188ad00ce0c7c65b87b90df10246695808b1a660174670804103763454033831f16d632dc04893910f524724aa88093849e2f62048c0411a560174670808b1a6613b40dd8067063e32dc0b7874118822dac0f58d1507ea1d5c4bb897900fa020403f93d3255a05dc0cc8ad311aa37fc0c5906b009e09a47da408b80ba4adc670408980ba338404492b71a650226182806780ba33840208d2b02de13c49398dd70e822b4cb0c8733188234c472282e30956347202ec05d00ce01be699831701e9019e02e83051a5613bc369887f1a622d949398ad280bb34aca9f805d1a6649f44ba834480bb0174695934d0376342a02ec0411a56078c3b28795104a1eb4a9f8d15272201f402e8d33269a05dc685405d808234ac0f187650f2a20943d68d15272201f497884d32a7e4bcc93e8975159901060028a1c807b03cc09c81ce807709d48d44005807642f401e945504b602a4020817d04be001407585e5287e028c1134005808200ec12d803d00ba019c00284a1262d001601e8005146654dc156810080cf00f42bb800504b602a401d804102fa29e4788831d055a3edc0bc8f8480bb05f403383c5044d00f602081450079001612d805d006a02a401e803b001601040be80bd006602241859081000a392c7a9902b2292515472785cc800b00f4020800502fa0f2c2e082d880bb00d4054803d0076002c020817d13ee06340b6818102f63fdc019830b1c96100c23c94b8807b00f401d90bc807b00ec0058041000a05f401e8561097a15942b38615116222b4019817d01d6097c2f28ad722965154049825f060a566434084d30c6100f601d800b017a00f4a08805c80b306447fd403b84a2574401d8041000a05f4418805906864c6c35f8a5b00de0c8c359406f82fa00cc0204059807640bcae88dd304b600ec418828b00b211ac06580c9008205f4037808b097e0032045c17d04be436486f90dd0d5e0822037c25b007620c41458c5900b301040be931b0d7e2b14019817d14b6097c5858209062e437a01dc3630082097c01d818b00b211c410d95d126361afc066814680b30d8c0b583a301d601048a48471229a5744153907104de40aa02bc37f0785010605e8041215a3ca4804800100de015c1a1805880df010451991b1017a01048568f2920120004a2a8059a1621c8c85440579e52402402190ad017a587400540418082015c857855d2159015e020828b001615848564041a15a3ca405e90090086015c02090a906c64024794836f02d63f84059805880830a2c85795d10196097c74a8dd3215201040a382e70e9a4842020d5d120123ca402086731fc2016637290b080af002caaf940e80970edc85440418ae603aca1e945501b500f601e8363008203ac145816b009611ac756404b807a0104794825b01d6574435f812680833ca401e8f510082012c7aa828100ae3c3414b95d11e2a09bc9478f1f11420a84462806e80af016478a826f1e3d012e01e825b00823d4c2358f4f01963ca40be825f2ba20abca2a82a91e6e1bc41c680930066012c6e985d1108a051a020c03d2a6e28cc02095d1055e0402020cf511e5200f47aa95d11e2a09bc78f82a7054240ba01ec25b007a05f40208f29078a2f32020c03d000a05f40208f290b3a066c0758f530b86015a020c00502fa097c794804107ea170c7a980330bc9010601e8f29001605f402081ff00ae033478840579e2a3d442be800b0d3e11ba01ec03d001605f412f80571e52022c02083f5012203ac2f28e9d03e625b2048c03d0016022c020858f032a46d2045c03d0116096c79b809101ae588c23c40d783fe03360498dcf019902463f48f2881173ca40be803307ea) (q (ReplayFast.packedGroup 6 0x23490590211dca00fc14283c5001640f4a5c8353008247448238bf31e960354018806b23c1010600c85b500822f5430b88b90f5a0244002867716d1024600c80410b6a2f5430b88b10fce22e4444818f01ce08ec04893bf1a5e0c4465a40b180da141c0c78019275602dc026806d016a15b412783cf03ae4e9c0ff81bf23a607dcb27841d016102d600c94890ad616ba058d1d3016202d40e6863d01de33f20c7c0b7009a01b400c85d70bbe3cd4abd93a7031e1ccc39f86d10e0a044c14d839505f615d20c7c0b70226082c00c870d016e01b42eb804d0bbe3cd4abd8261031e07fc15a93a704fe153c85083990b6e423213fc70d0bbe175ca5b8551083a408a105c0b700da175c02685df1e6a0064abd8261031e1414548871b21e60a84321418f8e0e1bfc361865e809b02dc0c78019041615b4a6085e12b0a169c02683270a2237ba12bcfaf05c105a658483111561039e35991ef0c2e22e43d680e702f60bfc7d781ba81cf4a1c2aa404d8416063c073804d055e5474036404d803215b415782b30bc2169c9d5806d083e00d4127843907e6594c026825681cf063c00c93ab041601b419381eb01ce547408985070dce05a213ec4371cb5095e19381eb2ca6113a125c4df2cd9082e00c82611ba6063c00c877b275656146dd824b04ea1a74105424b80324eac0ebc0190ada07fc6ec83ce831f01b428285d70bbe02dc0c781d700325384019851108b9075e33393c6831f0cb405b418989920c6a073c0190a2102deae8944300da02dc283847c816f02dc064d5d1078902de06480e70032224c1a78b170d1e2e1c2d387110ad253041a6806d2ba2093c05b850707c2108c1ba818e816f169c00c93ab2b0a02da073c0c900da15a400c824b04fa1db42eb921b037a093c073854f0c6a182c0c4855b04ae0e7a073c56901ce03248eb806d04fa175c90d81bd1c7a092c12781d91872075c37f817d003216d42ac836d2372156c70c833b159a11745ea95430fb109f613e80c900321dcc768427d9bae0322125d5d101920064036856904963b44ac293ab0ee61e1c1a881bf081e39b2125c01900da2d2432e836d0775032613e80c883af11c413f40c980323b440e1924b2406039c2b48019291239e473982fd21ba070c1fa869f03ae0324ae8817d1e6e167483d85410afa401a064c0c904fe55720ebc0e700325a3476840e7803215b4036824b002a0e9431b917501ce098487981d70b52175c98186912a55039e1258015074a45d431b94432ba201b42b680192c8e039c9ee91f4874b092c00a94432ba201b400c851b074a4eac9d389368a37510cae8942900d90e9600c93ab0c01039e2ef85d726ca06f407383a489f313e429744c58cb6196225ec58d2a950d761ae95a6843744bc019406d8386086c03684c50d7e0f1485e800124220f366868b6d0106075210dc019092213ac1e694052af609842b693c9237646a2036c0190ad6526c0e1821b097a01b41e6957b079d086e28484c506c6086c00c949b0ad655ec0fb83cd079d131600c851a873b135c6344179898a0e7416f82d502f1043e834810e840f4efc44288d1100a12cc3ae82dd0236523c10388ef28f507060e08fe08b070f2c8b083ea87f70cdc04f83fa87170e2c85045818be2517206fca7115f2037c55744e99662380c5864005800a13a2045c005011514d600285348aeb001459d4571800a25822b2c0050b450e76002839c829b00140a644dd800a13720dac0050369113e002844e81e300140784205800a08122adc005105d153600287148557001415541ab800a06aa003c005000d15260028a168a7700142cd4047800a011a29cc0051bf10f3e00283ce869700141a544f3800a13ca296c0051a3114760028fc886eb00141ba4519800a499a288c00526f913be002882c89d700146b844e7800a4ff2268c0050a39133e0028d5c898b001473f44bf800a36b225ec0051b2512ae00293fa894300143fe4491800a50aa23cc0052b2511be0028a2e88d30014a6e4465800a280a230c005286d025e002809684c300141304455800a26d2218c00513ad106600289e4882700144fc4411800a279a201c00513d10fae00289e287d300144f743cb800a27ca1d3c00513410e8600289d2871f00144de438d800a273a1a1c00513390c7600289c2862700144e8430b800a282217fc00514150bb600289c085cf001450342e1800a269216cc00513750a9600289d4853b00144f04297800a2762146c00514590a2e00289ac850300144dc4271800a28e2137c005141909a60028a2084bf00144d4425b800a2712128c0051431090e0028a14846f001450d4227800a27f2112c0051461084e0028a36842300144f641f3800a27d20f4c00513fd07560028a1e83a700144ed41cf800a267a0ddc00513bd066e00289ca832300144f5418d800a26ca0c5c005135d061e00289a2830700144db4181800a28120bdc005148105e600289fa82ef001451e415d800a28020a3c005147d051600289dc827300145114133800a269a097c005142504ae0028a0e824f00144e34119800a28ea080c005144d03ae00289f081b700144d840d9863e45a440340d787124dd2066c2a9002a45d2065c25d00810326238955c817b0e9c831905d075e3c6a059c3372392218c72f85952a424c349c587d507fe03643c540a983da) (ReplayFast.packedGroup 6 0x1b6c24c865880af33b467787610256078c2958887111a46240538cf100ea06bc0628b5900ae0292053c0d316b2005c0958ced03c638ec0198057014d034e018913e80bf005c0a18b5919da559c34780b7274233cc677812b1c76034c3d780b5035e035c29d837f00fa0f04afd805f06ee117c23381bd02624b6206bc68f19da1d8405b803102564704673838929860f042338ff081a733b43b0812b016e078c44688bb272e56bc67580d719cd029634f8e3b19e604ac6778ced03c600c48249543110e17bc45a93e30a8201ec88840578256005c028804f19da33bc3b080a503c625ac01980ff00fe02fc02b876701461994070818f065a3c2c2958cad00363204442888d04ca046c2248805058a0b1ca3d80d30391015e09580ff00fe00cc00b8051009e33b4677876103c625a44b58cf1210e4efc15e88850b12162c468805719d236fc6e3828f286605442dc966080af005c676812b016e33c49df888110a233bc09080571bf9048605b80a51796568c67340ff81fe04820a8c01719da02dc67893bf110a21941d1896912d63f7c674888b107236fa090d08708c503fe6768cef0ec204ac0f180e10a56092c44681af00e903864c59566816f04ac66b80b700aa05f400b40b784ba02dc4ba803116b238ec7a940b7816e04ac6768cd719e212bca4e8887116a078c12e8cef014a54bc2c68581179617ac30a8ce716b212e471d837f01c2000411f84eb01fe33a2070c07d0a124bca05bc12b19da335c67884af293a221c8c4888510ca1d740f1801700aa029c12a8dff1932026404f8ce717964e9c30494251fbd01d605b8ce9025633b40f18cef016a51f444388b5110a21943d78017014a2f2c070860900ea335c12a8975012633cc5ac872d1c01038634f812b19da078c677947d110221443b08ce70be237fc6fe8383270e150403d800a80eb0e8c00b80b719d2047434f812b19da078c67780b528fa2214432896912d601d41bf848d0e5a19fc34193872a8615745ac85b9189d01d60528bcb0c1202e4216872101c232c4126921300ea16c4101889081c30e8c05b8ce9025633b40f18cef016a51f444288651012029464092d1070a111416440b7816a518c22290a8816b005c0528bcb025633b40f190872ace12c43478cd7016a028467383890e424dd47758494816b1124a318c8080cb17cc04f833703c651f41ae84c9275e583c1258881111a013c02891c923da15fc2cf8065016a01a60349344816b11241ff8e97022e1f52052c24104c1006e05b825d186602d461b820b02424e74618801b185216fc26d9144803704849ce8c31016a30dc208817d14fa076c00d825d186617c40a880a506b630b425380e128f90546090939d186202d461b841102fa29f40ed801b04ba30cc2f88c61164d048600d842d04ba02b4090824725f20542123c20b024205f453e801b04ba30cc208924d0e66546c71f83c705322154938420b803610b412e850709e20542090c25d1866006c2f880b5186e05f453e8c31277e038644388b50f1d02d6208817d14fa076c00d80b704ba30cc97e85091862091c3b0802d015a12cc1e896610ae20f1c200807d12ce30a2016c93521ed006e61580e1273a0a6c28c8c31005a09746198609017205f453e80b52b564d4c00d95ef087a30b41bf83df07ba0474253947d110a219424484430206141c32c8476816b082c6148411164e020c12e8c330b86146461886e325ce136c142888318d21f9c18282fd0b7608ea016c17d273a10446138a7d00aa09746198975186e1d544a08c31096251840a590f506ba2214079807d005a027404d88650d9e02d41ac84f1185a389c090881518090386615825d1866104405680e1057e309c2c682b502fa29f453c8055274e30b4adb84b5290620fc1dc42b5815a097461984111732455415a42bf81c20974615817d14f2098403cc99b0c1202e4126843d2bde11e42e480790cc6008c101c2030ab209eca45429b84ba0982070cc2b015a0a6c0be8a7d215212cc2568c3101c230b215ed26d28fa1cb435b429b815a09746198411184e0a6c15ac17d14f90a6e2c6875b096a0a6c45d88d72b82517214dc7af0f8609540d8931c8533110c228938b18590a160a88c29186630dc5938285262a2e62142c41101063e9c0be81db14f905466148411186630bc615815110a222bc142843f186d0a162088c2f186630a4615815110a222046ee92fd186109fe03e85ce848f309c6188975015a146461988a7006614241238c8f1859091e6138c31082225d405684af1866527444388b50a3254bc2f5872d114e1604615888510ca091c03e8156848f30cc61884110126092a057c0af1bf908fe252867b2b9e06c4125420b92ea30da051c6650145047e08f852882eb0c3c0ba41fd81ce2a520fbc5672ac1075e3ab8530838f039c9aa406783c2019a0dfc0e72c2901ae2a3806a831f039c14c413b81ce5602078c0e7250903be07395cc8117022c073d2fd0061006600c803125fa45f205ac51901e102c6123831c80c700b40314091895e1162036c055027501ae2a9863e809b071c2ec404198fe2ea201fc337057a0afc0fe4031831e02dc00c8031064605b42b690e68063063c00c93ab016e0a1c026806d07ea02c4130823f03d60c9cad98dd70ea21cdc28381132a3a4ccc3a083950e16565403e8417083a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c0f082bf0ec62cc464983170b824f54ab2881f0e5622b437a86451ba11126224844f2af631c459882bf079623ac7d788af183e47246eb816d23da1ccc280444f889e0c7c60f444f96620afcabd8c711f5e11261278ba480d315fc021802700d10746284808a81db0744076443f849e006a0e8d643015a0afc0e8801b00622cc4a2a957b18e2170402941d182122a241a08078837307446478d4881db42a47f08f2902b2050c544407988920e8c00d8137057e0f2c598829b048201e46068c4912ba208440280ed037202b48278d75095a5164a498cc283730f2c15f895d103e22b435f89750c8a03f463840ed826e01e462490a880f30a6c224843f07964e9c076844f00f206e2227c137209e050c35f94551fc106e61e581db00360cc415f80ed12ba20949d38c5d023a06e43b18c9b089210fc02789471292018c3e040ed9662112400d82bf0ec60f2c0ed813700625744227803318e2170418b80ed2656434c26987fb1895113e14d83cb00f3028403c444980360afc1e581db187e1d7c056897518e22cc42e08317088b55943958fa111d110fe00d82bf0796076c09b8f290ed610fc8c4882325120c140518c7112c62cc221fc01b026e3ca462483cb03b621d47d88ba500f301e462a443988a21d0c0e284ca886f56ac7ec85452195108e28580130a05107e20c8faf071d107676b804311e90f9691792b5043e48aa0bfc1c3228900fe2f9809f066e00fc0bf43699cd62a8ca9641b5974a29c416a8bae82af0e0c0f982d502b903be7f08ffd03821ab47ff40e7831a06d414084d701b5004eabd8509002608141e2401381ce0a6c1b3945503fa59ccae884812902071c126801306d1039e1b392fd01ce48ac07795d1038e23649798df702ae40fc9d943679c0a022c9094195832a0002134c26904d90b7e01b8d4c84d3104c638965f18b5058e14085c10705053e09f85c1019504fe03892a31a5d040e120829a817f01c48eb8d2e812701fc04d8c9a80e305f40498ad704d2032c05f8bdd00e20524211407180e202fc5ee817d01262b5c13480cb0286108a038c3e500e205f456b851f070e107205fc24f00e1024e065876104d202fc6ff835d1a2e09a404f8bdd0c12078c065947d110a21941f280710ee61e1c69086c10cf2024a05fc3e502fa2b5c286838700e32dbc065876119ca01c40be8ad70a3e02fc690852525d2053ca508c8d083e311205fc17d00e20f94a318c8d1e5101c6065826903c605f456b8ce516de0b7c8d588250f5a0f94aa4850d274e325421b8bdd0286147c7f0842f017e14ec9c880991a2e09341cb81130206562c0389171065e3e4205fc17d15ae09a467282df2a92050c7f081e316de46ac1f2850d103a04fc0278051066225fc4be808300fe02fc68783ff06b634a40b1800f106a0d9c0b54437a6124ce411992e285bf05f46728ad70a3e323416f8149188a528420fc239120d0f9669a841f07ca4e9c38b441f9a6a325420f82dd02fa2b5a20fc41f17ba10dc1278ce4886f34d428f806f2a92323c38b441f9a6a147c20f8717191e01ba20fc0cb084609a21f2c269019634d4a4e888d104e107c8d583e4883f09a4065841f084713245b7441f97ba093c15d441d9a4234bc9ec80ca882f1a3c12ec095011a15ea0b4c25d02d101e612e80788823097426e41b584ba06d2104c25d041103d612e80f4880309743e543f384ba2d3a1f1c25d0a990f7e12e85168163097405843dd84ba34ea1ebc25d11d9011e12e8046879f097462f434584ba0d121ddc25d07c50ee612e84c6818f097406343b784ba303a1d2c25d09550e7e12e937a8733097423c439584ba511a1c8c25d27d50e1612e8d4e8707097422a430b84ba0c2a1bbc25d18410dd612e8ab086db0974669435984ba2e9a1a9c25d14e50cee12e8c56863b09746b4431b84ba2ba2187c25d160d0bee12e8c9e85cb097458042c984ba2fc2112c25d0449084e12e821283e709740f942c784ba2a2a162c25d1a010afe12e8c6c857b097457942b584ba2a7a14cc25d17fd05de12e817682bb09740ae414784ba051a0a2c25d028904e612e8138851f097463d428584ba2f0a136c25d18e9099612e8ccc84c309745fc425584ba2bea123c25d176108fe12e8d80843709744a6421784ba253a105c25d1585080e12e8d5483db097462641c984ba32fa0a8c25d161104ae12e8d56824f09746c1412584ba329a090c25d1801045e12e8d8681ff097463340e184ba03d45b98b15024e24b4032801681af09741408b0916162c143ff8a76818b0e241c8844e816f1574876404b80963ca205ac217043500f617281dd2a9e00f4121858d096a567a01ec75f007a345c97e8b651a2500f605a83170b821d7c4b8896f03ba03b45b284d31a2607b401e40b5862e170417281dd2a9e207c456876303620f5c07e86a918de02fc93d403d862e170417281dd2a9e208c45a881f115a20943d6876306620f5c0619535273203f42c58589010201fc2f6803d0c8e1aa43e081170f8d029e00c90ae814b0294804846b024a42c2052c0a508e2067a052d07f0b6a1c7c44a94c521520edc11a8b7906de2dba043c4730b0a1b0203ac68d0d81017e013804f010d015e12e817d19da33bc3b0812b03c6015c843956700be01d429491e7111a06bc05a40758d1e4e8405b8ced09a609b44c28451265a) (ReplayFast.packedGroup 6 0x78c927966924ba020c8c688851102220c44693190e5a1cac2f885ef0bda59ac40888710fce21340d781b101360274001840b081a0d5c1da856101ba054c26083d92706212c3c680fd0f8e09ac24f800f0c5d054e952884107b103760fd823a801f15841da835702a603f411d81fb05de003c0c483d9108e3de4462882b03ee1fdc06e41898982111c45f81f682a7212c46483d903ee130207ec7e3043a08ea07cc0790ec2170407c815303c6062407e924f18d259a492e849311064c6418885ed0abe1f9c42687ed0106075c02e840d0136000c1da823b0cd6087207ec6e3001201e401884d309b62dc40b7961901fa44fa0c4c07902a6078c07c85c10dc6002400d831718d23694a9f934d09a62dc43958cc102de03f447480170c8a129c9968c4682a703e42e080790322136c0a9801b03ca16820a9c15302fa0e9a0a9c07901f206440a984db0b8204dc0ef84b309ce124c056864506c1054e26d85c12956521c44685f3031103e62e080090062054c86f831101f210640b6913f00f200c411083a709ce12cc05684171f710886283898082a701e4371800902a6100c12683a703ce0424158822109461c2c1f44221849a0e9c2e082212a9607942c6889700350ac626992610a6908862e0822128f909362e0876103be3c9c2588221911a4ebc0c4c827054a0d2421f40f9806200240a981790a0e03e20bcd46b1f71054e2e0800900f200c486f83170036054cb0c80ad1a92043c0b986ef2b4105ce03c80ad1a9216340c441538012170401890df062e006c18880790212043c26984d7130219540b78c1c821f00c428391448013054c0f98079001255ec1368305063e0ddc364934f03da1d5c1108179069a093c1ac810f01fe135c9a59350821f13d4087404d9d0a1cfc27a816f25620f6c75481730099054e0048153049a55ec209424d82a601e43b0822102f200241a68305006255ec18f8c25049e2eac2f9809f132a4b7c98c898d18d601f42948c5102de134c1ed8199849a06620a9c079060a0ac463484db09a61704004834d057e093c08492f300fa242c5ce8c7f02a50afe004831f00f20c141588c6909b6134c11085c1218205e41a682bf05863ebc5ce8ba3021f3a141ed816f021e1cfc26581731d524a5c026c04d0b321102161c7611832307453d8b971d0a0f6c0b7809f0e7e05cc7548e2d1cb6305a15fc24f00110ac61108079060a17048608179001203ac18f841f08320a94364860901724abc8bd81908443002403c81e303e655ec18f8413083e07e612782a4839b31fc59c417980120d3c1828079039a07cc10887610be255ec18f84130832380419986c9117222bc45883fd07a6222440888ad09a614d433c883302de07e4a3e81a303be1eac1d3817904c64b3c34383ea83f3191433c86a10d7a02b20e6c1cd001255ec18f81f90442316c60d8faf04d3093c5cf422180f207e43b0816f00120c7cabd81e3069e0c1401885f101422634110807d04d231441ee8c1918d23804aa18ec50d92134c45a83f701fa19e4360426980f205bc004957b069e0d3401884f52532066412683c707a20d1c2e08079151e03dc2598787015909362658467085108860fc8009063e55ec03c81e30562309496f824f175507e6004831f00f20ddc19d80a103f201f49c887a923925544127835883f30c1403c80092af609b418f83770d92078c95781ed09ea05bc3ab803125320b1c7168fb90195073603c81e300120c1418f957b03420ddc19d80ff04da1b240b380a10eae4e5c26b90c1110259ac11992f6834301e40d08c5b073a314a0d0c5f1037222e40d08e0118d506e603c876103c600c444487ad10ae14ac29493911f6237f493884d316e201f41d683c712ce30f20d0c0a10be201e43b081e3102e22e470095af0c32254c4aa8c250b7a16e419981670d9a4b048d283d5046618a42bc8269015e10142a186a3090a0b0c3444179874e1cc41f440fd9e3a1cc480f40ed8d3e06e2004c30500f2006c93c882511120024076832f01fa4bc40be80ad00f212cc3bf95f7277503f6730807881db0024056830500f2006c93c881d10222094444829b01da06e4a9f40ed864a02b418280790062004c3c2817d006603b485484b30efe2a1c53d915103f2197433792c10d2e083c41b40ed8f0a02b403c8031006642a4259877f058e0e9c54385091bba48ac80f825d12cd00264ba80ed02fa0c1403c801b24f2207c4568825111207940bc947d00124e9c07e80f682f301e493c8825111207cc13682c7269a00940f6924b019500261828079003649e440f88ad104a22243b280fd001201c207ecfa101f901c60388f27151d00261828079003649e4412888903ca51f414d842f065e480c97886bf0c8a0024a278e7901ee088472e865881db05f41828079003649e44128857053600cc19780ed039a05e4a9f8ea124061afc0048e79044252d41db817905ee1964262838b1cba0dfc6058dfd094e2a0a004c4d30fc206840048b7106de11d20e6c1cd053503b6197830500f2006c93c882511120a6ca9f92f1240603b40e6d68d102a0be40e6842f049903b6269807900361d942ce8a851e4e1a3c4c293bc80f300c4076844900f22a2415f8c7107960f944ba8ca087cb14241f243cb857e31c4076844900f22a2401880a3194248bc95a82ab08fd0afe07684490796)) (q (ReplayFast.packedGroup 6 0x3a64750803305fa0f9c1828031032e01f413c862307ba36c2013d1e311024724444888d0be6497ca2887611c064c4c8f6857f004e00e417882f307f600bc01f813d0d4a0ba48c88e968057003c2f9807903c6493c70193131102221c980925f116a157400785f3239215fc02191ed0b3e204401380092cca1dcc03c8761124e2cdc9a484f700d2375c20383050429003e07a800980f20024007802b0036010409b8b65015a028c1368317269a54fc97881ed0772135c1ad80fe8083003c0be82c68057003c0f98079049e0d6401580ad008207b4041855700a20f3c8e282c68083003c0048041058e141c660405183c64d849df4041805602b403c875d049e003c0f98359013e078c10d8217001200c471693bf0196220444381eb239221448c4917f01860144027807f00820cec96a931f016608cc11782dd21110106004803106de141c9b49333084209f41df402b80125862007c00900f200ac05180ad008201c41d38b65003607e4004802b014602b403c804100e20e9c9df8887116a2d9400d84b3001e170c0c885f328ba03aa038c041001200ac05180790182413c264807114be093c212801a80e301e402080090056028c060904f2b4e221443284c900e202b400785c300aa2d9400d87ed019e09a4076948306fe4d4c02080090056028c82792bd082103b61278ba0819f002401580a3015a01e45b2801b0082030482784c9001e170c3f695a7110e22d48c4803107a24e4429983c700fa0ec40b940c180e20104004802b014602b400785c300f2030426480cf00aa2d9400d87ed01d7093c02080090056028c01884230821033e26481e3015a297c0678a832b4629fc453824f274e29e2067c4c914be569c44391892cba54fc21f40c18082002401580a3001e170c6a4924b203d01c602080090056028c056800f0b8601e40388d490f4e12cc80f83a703c64af41d3837f071221cc54140718082002401580a3015a01c41d38583274e01c4004802b014602b403c8041074e4efc44287bf03be0fa401992aa80e3002401580a3015a003c03c84c90a2608d4ae88f37218a43745aa9016808300ac0048509198100ae00780f900f21d8400494d300560f7c060807103ce033c02084a30e16318a020c41304960264660804123ed033ea69841300fa08d4119819f247e134c27a8c25249e3844635407187be104c0f18761151e01c487a84b1263208d4a9f843f1755030620980f30212052c547402b81f2003ca6985c30b7a002403c80310746141c1b780eb08564da4005807d06ca20ac0158cc100f22a3c07b84b3086e02b2015c95512a6104cad384c90496221c5d5809b013a46249bb80c1019e00ac3be40eb801e534c07c84130a0e002403c803118b603b403e80eb033e259c939816f02220f1c1e88e5101ed03b607c84130142003ca698507001201e4018939104961ea44288cc124e22a3c07b83c70966259c20b80ac81d703e42098c5b03722094007807900fa08d493c81a12136006a007c009001e134c660807901f203b4209817903c6598462d95430e5a13245d58a8f01d6568c631811d0ed105e607680f9151e003c07584d300f2002401884b301ee02b434781790d1e0d6c9948451130a10e48b994c30b5905e65b8836f04ba10aa076c0ed00624522076c009014602b400784d301d601e407686af0a4205e400d829b2ac617c466080ad00f212cc3d395a3150505e600784d301da002405180ad00f212cc018824f03de0c841d38a5f04322622076c009001e134c018871f0c8a4cbc03c80a3015a03b40bc801b16ca55241d392b5045905e612781ef054a4eb41d340ed814602b426981e3293a550c442872d11a2022487e40eb801e134c0048079006203ac051871f015a19140bc840303c603b4a4e84c92a8622145cd872d11a2093c15d90fc81db03b40564179814602b42c684af0c2a22e4444947d1cc2076490d801a81d7003c07c813f09a601e43b080090826330454790f509c6052a007c0f900f21d8400481d703c6493c98c800f01d6028c5d5813f049e006c0be8a8f21ea052c2588fd100fa03cc609883b102903ae007807903ae078c3b0924f263202b40c48b9b049e0aec48b400f80f2075c92796690be217ac395872d03c61d8498c800f01f200240bc81ad014602b407587ed0036416c16d8cc5016a330425d8c0881d701e407c800f03ae078c3b0924f263259a4396872b0bd617c40bc80eb035b1d845d58c5b18a24a54ad19353017231ac631837f2042573c1e381ad098505e603c81d72cd217c42f581e30ec2493c98c800f01f200240188179015a028c5d58c5b18a2568c05c80f72042451420a91f682f301e40eb924f111a209c0f187612632497400780310d521abc8d5801b0fda05e48a640eb806203aa0ebc00f01f200c4209819101d714148a2400f81f2002403c800f0826028c05680eb00fa075ca4385f3054a093c05a852c83af12cc8fb83a681d701e407c800f0012104c05180ad0312100c01880eb0886075c259851d074e47ec284932e83af01e407c800f290e51dc2f885f31106084427f82a4831312bc25e40eb801203e403c800f0826028c056818901d6004c0eb94870966147464783a683af01e42f585f10be6084415280b908820dfc1c483e90a3a121ca3b418981f201e4007841301bb004c3c2400f8ec2) (q (ReplayFast.packedGroup 6 0x94c576803312ea229c57540418b86221c45a861511062134000851f0062078c26d961b09264514206855f1196016201fc3f50c120004aeb802d806a025a015c01b03c60fd447c802b14ba367c2df808f1f4e22144418a4310ca2134206840b078e00b41d1803f085a1c841bf838914a6149c24992350362026c04e85670e5a17bc2f6848f0c46000c0a9403f8036078c0158a5d011e221c45a85bf0ec256bc528402d87ea00ac6cf8a5d0b7e006c0f1808f1106213420583c7081a22044288fa71486147c0188a4d087a29448de8dfd075e261a015c01b03c600cc0158975149a229c52d402b8ec2006c06e801314aa1354701966b1486028421e8a508037006c127803f00361dcc015804101ba0d0c1408383039e201c12b401b8056010406e834302c60a04016800906324a8c0c68031070604cc1a4888f104a0a2c44481cb0036005a020c03f07064a8c0c68761005a002406d8041050200cc33280a30ece063c182832b05c204cc785834b08f6061a020c6e30082058c1a14041a546063406d84d70d8e00fc0208645009e1dccad680db0082191401f802b0d8e4a8c0c684d7009e3ae40c383350ee60e0c3b0818b0d0e018c034850706de0392034c6c72546063426b804f0082191401f802d00123ae40c387730706005c0ba880705c1018e2f5844a809f4a8c0c6802d001204cc279831524fd0106951818d09ae0104951810e80834a8c0c684d70d8e4b4c0d183830ec21bcc473881b24a6110c444852327520f1c0d488dd007e00ac00b8115051608340c5848307a617cc21e81ce807f00ac1c192a3031a1d840168009030600fc14086490082005c2df84db009e036c363811519ea3a3c14581a311ce222440d93a90a46494c1e384d108860e24a61849b0e8a152a027d2a3031a00fc1408041002e136c1c185bf005a00240c186490062115c27891f122bd010601f8281254606340c1802b07061d8401885070082062c268867b009e036c0b781cb06860a2c0b185f12cc238040d281a9116622bc1e988650d8a122c22184cc809f060c02092a309a200b4004803f050219240c683830d8e135c1a1831919950106951818d0306141c02081eb007e0a04018804501b6135c1a1816322a6456c35790b6808b141c0b7845120ea3942020c02d0012060c01f82810c924a8c0c6813308d211340428dd5104a062c06d888902de13c400d930f059a005a01fc02d00124a8c0c6850901160b84abd8133060e00fc268953e807f00cc95181832af613cc0998dc5103a204401680090a12022c170830724fa036c8d282631f1a1282015c041005655ec140402b80564a8c12f818d005a00241c188b311a201140c18649095e16343588729007d011645c8857111201140d3804103d64a8c12f8383031a1d84018804f2956148c00b84d309ae036c0b7835b03160e04145804d07b602340cc404f808222c4456804503464a8c12f8383031a00c429084a30316013c00b85bf228a13c406d8eef00a30c14b0c404f825a1a3c45788111172206c0f5802d0012141c1ad80db24a6110c421849d030e0714098886d1d520b84011808d21350116951825f031a0e0c02284af0946060c0c5802b117222249cb92e701b60d6c00b4045a54606348248887116a00ae0208383068623ac0154041a54604cc279804500820a02022c25f254606341c1803312ea229c0c14041a546097c0c6802d00120c548ed953f269a4bc40c184a3002e135c0c5835b01b500fe8f48342805f0c7c3e8402d870600b40178133068600fc1408163062e010436286c70d92036c1708e8506460a2c44781132bfa0632020c02f02660d0c01f8281062e058c14d802d070601040c684f3111e14fc14584d7252a036a020d2f9005900fe01680398ce606fa017c327049e1f440168e9303d6044c2838741004205bc073402da5460d0c00b818d005a0cb4193828104a604ca016c031005a55e4140402d82260e0c00b818d0ec20d0c2e184db04a604cc0f595b30306062412f802d06220b84160816d0caa1ef40c384f1092213ac19a867d01b61b74363844b0be217cc14581cf0e4202e41c481350a7900b60c6838304a604cc26d80310b8643ac27880db23d617cc015c24f039d006e1c1818d09e64b9a004d2a30011003e05087611936092c3578972801300b400d824f001e00240be8a45007201e401580ad007e2c8c16e8f072946046c1c7802f009e493c44681e3124a249c58684e900c60fea01fc00902fa00ac9d38044805f00240078079071e00e4016801b262600ba015c02d003600241c78039005600ba01cc02d0036002401c957b0e9500e601f8039005a006c004838f001e01e495b9273130621ec59b807d02aa136c1258b2b0132073201fc039005a006c00480792cca2cdc88584db165500e6016801b00f200241c78925124e003c522803f2cca2cdc3a584db16560d6c59684a7007100fe0048a451e0e00b400d8009124a249c1c7800f00f255ec59b84db00730194017c24f161900b601784d30682003c004838f02fa4a745228079006200b459b874b09b62cac1ad8b2d094e39d4a9f946f060a0bf43488104805f0d04004838f02fa4a7452280791d42236c081803328de2c3417e86911d325a3413d802f022252d43f5402f80f200240be8a450682003c1c7929d11b651bc34882d1037a) (ReplayFast.packedGroup 6 0xce2047c4d3011600e40e38007006a02340ad957b00662b54a578e1a80733a5401c95d080b7493c98c8bdb049e07540f180cb0ec2493c98c8ce30576236a021c14f00323d4c8a4902b215e010c0478e97056e0ae483885771ff60504014805b0f3e2294947914d019a06da047c0191ea640ac02187d523261e7444d928f229a51544788ffa810b59ec8ab40799062000a039c095011a008a016d1d70535005e039802c8007000c00b40718eaa17048e04069863e05b44038733060212fc00385070ca90166155921c807f0b04004402b8006005c2838013003600ac01f807d049e01a40f1805914a229ac48592df0b822aac0458aec80b301a400180170a0e092401f807d0062004c00d80a10be24cc49c880af12e6092c3d483ab10a210cc1e3842106de293402c814e80d3093c00180170a0e092401580310026295c5388ae700d210841b1836f02d61954557957b1f5e2c12034c01314e217cc52b801b078e49c4abd8851242e2c12015c03f049e00aa01fc003002e092401885071f7210ac1b1816b297a0c9cae8402b8006005c124803103d6004c00d807d011a01340158a571486295404f8e030496135c52e966508463eaa015c1eb0006005c046804d0492141c009802b007e001c32a403f80fa006c01f81e32af629dc96f8ab480b33a4cae8403f8062006c5388af9160a2abc0208994805707ac0018017011a013403e80130b8200ac01f801b1216135c537403f8006005c0f5804d049200c40098a7115f20164b0c803f1606581c568405980360c1418f8995155d00fe124803126d2141c0f593331cb61cdc6eb402b8026170400180170492043a009c003002e03d4951802b04aa141c00d82e503c6004c0a8875709ae4e5c4408883111a2044456882712c6082c01f90db02a20c640b4870f001100fe3638305063e0c9c37b8375001219143249067061e3ae415a40138006005c07a92a30056095428380310066022c1ba804100260cac19681670d9a0b941058829103a204417a82630012521494d82b52c8a3e341ca4013a54600c400180170a0e00cc00d82e503c603c4051932f0c8a0c3c93182bd002600fc03e81fc80270dbc009825d2ccd00fe187801b01960244962809f007e082a020c305061a00be9a08008805700bc015820b01ea000c95182e50062005c0208151086a49f401983952a91010600d816f05ca1d940188349104a22249b48fb91ca2032c0d982bc805f4a8c172802b04161d9407a829b0006005c00d807d252a0c6c0508c9b258e00cc18b815080574a8c0018017005601f400d82e503c605bc1f08095011a4adc0f58151009a1d5c18d93912312221c2958e51072a1dcc17b402b8006005c27692a3006210ac0b787412ba1000e001802f02a200ac172803101ea010426984d504aa022c95b843524fa03741ba820b068a30ea020c003005e054401582e50066236cabd820a807f093c1a9402f8036000c01582e503c603d4041808f09b617142938883013e0284426835309f60c6a015d1d7000603d497e81510b8a006c041829b0802082c9ea8317104a207c3d687e726ae08f418d820f0929000e015803f008200bc00181d125461d6c2e1801b010613cc56090d31609000e01f802f00821d6c2e1801b010600ac02c92fd0066244c48a84f315822abc0498a6512ba558c7b48c9b0612000c40e858d0b16027402d85f910221e5c24f93a480b300ac01f8041005e0a6c00680590eb6170c00d8083254613cc8698ac080b31d6c2e1801b158e2ad40f092ff2b22559440e872b0bd6204405d402f80821d6c01f85c30036016403492fd005e2ad4038824f14ed01c69da879122c500be017806980b200ac582876d00d24874155818e80d301640158b05256e00fc00d824f01be018e749800880b300fc015805909ca018c1278a7080c7006c7d788eb155e22bc98383ee80b300fc015805915f21de41278a6f1f5e201c556405987ea1b8c0e18041007e170c00d808300561364127805900c605fc0ca90de80c70c143e840598d8e1d6c2e18a71066e17cc7d791eb08962abc18c867d00120b0454e40418056010402c806312ea2c12031c02b00824e7402c4041805601049518b0280834e74015803f0082018c18285c309e611145604063849e0cac18f91d7160a0bac5384041807e00ac020824f2c32016437186b3005e2c0a020c03f0b860fd4020800900c61b8c18c81c321bd018e0158062808300ac020806380b2028c9ce8b0480b32c2c97e8b02808300fc2e1802b003601045818ac503c20c5c9b780a915f901061fa86e3038600fc2e190df007e00ac18b939d158100fe01592a314ad00ae01f801b0056020c03e81e30082297491a872b0be202ac1278a51060a0fd452e8a4b062a00248ec93148083006c01580830a3e00c40f180330082292c46d84d5081229547b480dd086a013e1eb8a4c8083093c01fc01b0056020c47c88fb03c61d8452185f3246a297414d832b256e295426a8793023e2922015c01b0056170c485803f05360104abd8a768083006c2e1890b11fe23f40f1808f09b6586c02e8c610926220c1be8c690012026c2f785ed0abe1f9c18895b301fa29d432387c8807f00ac00d81e3007e013c1d180590082023a02cc02b007e006c28f85c3266200c45768033215d013e2e1801b2662078c565824f1576)))) (q (q (ReplayFast.packedGroup 6 0x974a8e40778a3e034a022c04b05322c7c2e0829b002e05f40f581e30a3e00c4b0d84db09ae2f945fb8045039629b48f7954280970a6c0be804b00120274015404b805612cc85480a1277e220425983270eae012c05385c10dda01dcad082c10c1e1a942038b10814f4efc44388b5110622b419381e30eae147c01895af0c2a185c2c686ab0e563a3c67a84d309ae044c3a0914d1b3605bc330867517d22f842078bd6809702849df8887116a220c45687570096185430b86ab2b71012e05093bf1102204425981eb064e0d4439a85bf0b822c54491892100ee0b04588804b0f56098c0898507059d02861a984b3013a002419380f521520b74123823912f60a1418882a91b79027625983a880ef01dc52140999ba6002204bd5b3001102560f181df003502460be836f00f1022e2df813e8113052477f407b968e29745c68207172501de1038b0e80e31574401406b925e0382033c2b300110186000829a80bf03d45c98b8d07421ffc59040578036129c112404b835e05840b2824b00be0d72020c8492b4d00e6a688a4a805300647948f9d1f323dd401485631f3500a614d82410072107401481c080470e2421d806b072e18141df837106e61564086845b004500f604a808d0bd2031201bce250b0d00ce13a82a304460dea006c019207d002e00083c5000e056400590a900023ca47f0814306de000a005c007001657440068dd3040a01f40ac824f08ca031c00083c3087a0dfc19e930b106213cc00ed2f90005003600595d10ae6000413b90f3003a133a005c3c50003005c00680012b324842000c00b00e2093c00680370542574400080d102e20cfc0194037849e003400b869f0016006401e82ad04020abc0ac80370092014a01ec0170d3e0024ae88e19092e05f45494035843e03ea006c00d049e005c34f800b007a01042c6804b1c3200d4003920f02b2125c00980c7009b12d4854404b8082002c127800d007a005c34f820508e210f4a35804b02b219cc357804d29f9010600580412179012606380330b820da2020c00b049e003401e800702b251ac00b869f040a10f433990ad009a03a201ec86f008100360058071002e36f400c8053046a376c00380ef02b2093c34f800b0f120024100800d0606429440c8061087a4d04026400d800e056434f86ad0dda1aac7ac814100660224006403784ea0a0c111948a8003002c000904704660122005c24f0015007e19480088017005c34f801f014e053c97e80cb0b86005c34f801f001601f411a80371e7a3fcc20d873a806f005c34f801f00fa0064282842706ce0a52005c14f25fa032c2e180170d3e007c01b8505001500de79e850f191e1cea005c057029e4bf400b869f003e032c3ad801900ee0004005842106c605ac01b806712ba4b944128d13007a22242b78acb05be3444094801d08a616ac8794037806e005c34f801f046e55245b28549003652c41bc90f3003a056a005c14f25fa01dc00080570662005c34f801f01961d6c0458095001608dc12182e703ca46acaa485f1122220742a486a300f65194128407b82de3942005c14f25fa005c065875b00ce257497288251a261eb4005407780f6053a005c5c31cea2d94b368a650002027410283b30015015e0a792fd0196170c02b807700f712541b3843c80ef4bf400b869f00ee05f47234077a5fa032c00c826f19b2337c1e880a1078e092c03e850b084d007e12082bb00ee042a00bc01700f6007a00bd0bd002d023e08c85c10425016e336800880830064a4c955d046a0102024c01900833d4c2709148804b38dc48282890179007e0be8025002e0124020801f00b20154097831702f5016656283171615007e00c801f002e01241f1804100b6437a020c059002e01241f1802500820e6404740418032488c284805500820bfa02cc01f00b204ea044d62306d101fe08980088093007c0248f3700323d4c11a82090002001c41840499e6e00647a98231046a3c6400084bf1e52142c044401f8092007c0198f28803f01fc0248025060a005c00c8f530122025c0bb82c5003e045a04bc5c11a0a31cc0bd4091863a17046b54049804a0a6c00b830500920f8c9a9808f811e04bc00d828d03ba4a242f888252aca222402d83c925fa09c2047c055158a31cc575407f804a0a6c9a98049802e0124038c04b2159016e2e0820900aa05ea024c0250536016c9d38049092e00cc0b8405b804a29e40198323073201361bf839b018e0da4232807106790096127801723ae023cabd802500fe013404b8c0317f629d43aa90f4809b023cabd807f03d60424036805b178a300c5fd83110d9217040f1933118d202ac8608beb09a62f945fb92f3011a013202dc09f01021d84485805b07e502066c28faf199d01fe0dd817b01223ebc08482ff00db01a43de402580fa55ec00b91d7011e05f4048808100fe025c6018bfb127624f453a87550b82078c01284b1029601b471688812a8603cc0d7809d10221cac3de8bc506220bd406a828923c1025e00b8091013e00ac02a81db25da3614049c7611c59024613881bb02f6006c2e08290811f08fc0bb829903c6027cabd8117077601747168203002609fc02dd66b09a607d49794017a546005c4ba804280730a6c120857d11a5005e0218d2d03aa078c065876100b600642698039011e0f346868001002e) (ReplayFast.packedGroup 6 0x3e0028099013604dc0079385274e2d04024400f800a026402d809b03b604dc8548b4100c6003c5c64009800a016c07a85f300120e3412d8099062654bc0be80948013001402d809902fa03d40048023012a583c9d7804f000a03d402081fb001624ac03280630115008e07a8b6914ae45545c5401d81ea569c4408851110a219402081fb026e01d40328355127237f4a418931004624ca007c00501921cd4053809f01ea17cc058897b01da3a6405c910f00fa0234a0f806a8017076c02a80f50be6002c1c6952f0625002e07a85f3013e0d742cb8b8a800b05f4002880100160f1403080e1215201a47948f8925fa06ac5ab8a4d015a1f7c9b8814329da0a7a005c00510021afcb189455078a018400590a91e523e24041400b80c252d435f810300165a3440a802d006a20ea005c03901860b4a002c00f0142040c00280910016038a007c005001e012400e400f8206001404c955b0066556c27c8078800b0284081803701220014005800f28aa011ca5e8002801f0284048813b006e0284048800502060264018800b00fe0e8c023802900e208d40298058800b028404880370132040c07a90a9270a4e9c002805d28aa011c7f08a5b14ae292c01d80cf03e212dc007405d8142024409d8099006e42a49c293a7014200c4048807b112a134c01d804980fe011a01dc7c514ad00de04c80a10206024401b800b007602d405d94550c8a040c00584f301a620ec26982cb018e0124642849306d100ee08180370016028404880b50132040c01b8031014200ec0638049190a11941b4805300ba0374788403b813200dc081800b0062028404880d100660f1405e80d52422082201bc0b3013213cc050810301ea13bcaad9243274e031401b938506fe51f444088511bfa19044cd91e501ca00ea05ec0bd101d035669c8258817b392c55240a180c2026405e955b1e52028452690a900fe0222050c0612ab63ca405090ac817b040c01b839b092e02f41cc40378162033406a80b3018a03ac8c2803b01ca00dc07440a181420f5a055d23500c9029667b80d680e33ca486e80711f220294844400981560022016c90900590006000802c8017002c0164033805a00cc004403d848200f202fc24100bd01d61208074808b0904022407b80f60022077c28702ad035e12080d680d70904035403b80760022076c107001103ae879802c81d346ec01640e7850e14e2072c2230059038e27e800881c30a1c95040df84820a1c76140dd9286002206dd51d001103566ec802c8043008400440d3ace60022068d6230011033ead1802c819b09d400440c9ab060022062c2770011030e143946e81830a1c23040bd84e6002205dc2a9001102e615380088167080400440b183fe0022038cf2921ba422480c907b072601c2048c091015f0a1c0644091878a00241568090808f011c7f040ad850e562a055cdd31f5502a6115852a8117022c06540a181ea04dc02a8b450162099c1894097a43611fca84408381122932034c4f300d101d6aaa806a80d30fb407a405b849e00b2028c6730011011604d829a805b00b40224047a152050c79440458536011c18f8044808f0a6cb0c80510142011a028c0ad179e011418f80ad179e01140348b1d006207ac036816d033a044c283850908da13c4004835f17c63bac5fe83191c11011e5fd80af010602ca022c09b008a55ec02391d717f9011e02380a1015e02ca023c975070e01145fa84a70d7e591c8548bb505aa016a022c137008e0ccc36491d7006201443aa80970b820c4403a804503be02ac3b983870d7e591c90194b50d82191433c883311ce237417b888907a617c405481eb0e723c241f090c117d102a65ef95a7052d01d602380970622475c02886c9026e01d41c386bf2c8e2fbc3228baf1066238c40295b3001206d4a7240758dc6475c5fd8047012e0c4402885c1006204dc03a832721ca422453682dd274e2eba03acbfb001201d4171950d2151025e02391d700a22c74364804503be1dccad9961900120c140558b15070e0bdcb238b1907c22c3c1de8b1a80eb55f499e405184c201141c396470592091c25390a905aa025a023c29b008e2f14028808323ae2f02028c047178a4bf40548bc0808f01440238bc680a301445dd8285273a2f04218869f00ba2c42028c047178e01446dc8a6280a34e740288009178210c4ad98bb700ea504c5dc407589621cbca9f807d0a2901465e08051176e0c54a9f934d25e22eec26b8bbf06b62ef4253817d14c5014621882851782078c3b980511622170463490c10d7e01d426d8bbf17760f8432c40b3808a300a057c0a9015a55ec5e840ad86820a6a054c0a10535020e0508083008a2f4c0908b6514ee02a473a82db22de2ed2054c04501422f4c5b28a77094a323c5fa40a1808a0284054817d14ed02a625980e307520022053c32700110286031809d013705f40154083808a011c14e40458a3e00c4022814503760b642e0829b0136020c19390e5062210c403682c10aee0362041c04503760a6c041809b894a12cc0e991c50035020e00481bb215201de171804b82fa006a022c04b053605f414c8b1f002e17040228009064e0174ac18be50e6a01da02ec017074617040f184db0b8e48d4973808300ba31a424985ed0bde220c04d83110abe164c3f380fd114901de28f807714da)) (q (ReplayFast.packedGroup 5 0x42f45b48b6d1d162cf200acc8f0a6d002e002801101ea3eac02d800980460024b07800b07ad004600180af00221afc19f9480802300140018801069e016c90186bf296a591c360948128aa18cc34783f90022005469f8c35004a002607a85f30011003e04d800480132da4494892b149a02540554003800a475c0028063000a0024001801f001e0074259809a803b0014018809b026e007401085c100fe392c02340218132159200ec09902ed003e001804b000a00c4004800300b6007c01090a903be003c16e801d0746029c01680270052051c188830a804f001405392650b8204040138180803b001401880090006016c00f802121520b7400781df029e064c0ae81470b8a04e400e80268043001402d809b03be02640bd81770be61704aa1401f800a00c4010801f0a1200ba010c0050062023c04c827100a6026c007846f274e07a416e8067008d003e01090a880070014004805b0132000c03180050136003c01a84b303b600c4053802d00fe011c12c80891c9600cc1188244806b00140318005001e026c053802d006a049c132807f0622096201ac005026e00b401a80c90e6a1d4405381db013e00c42f9898d006e0a4c6a9825d01b500de0ed85c125da014c0338088806b020411f400f800a018c002809b001e132485483a300620074016802900660b742ab8035062204ac0138124806b00b41478027039100ce08b831106d900a686e90e51e6e405c01480b6805b001403680b901b100a68548259202e02e415c9058801f001403190a90062007400782dd00420e1401382fb0b82328a013c00501921cd4066897b05a23a6405c80731075008602980671c95003e00290a9006208fc6c285c11c96439405c831101b2333a001c0050132002402d8017001e000c257802680070014014817d0006004c56881eb00c6141c052807f00420baa014c005002e12d4013c0630085003e0028009002e026402d809f001e13243ae80cb1c5a05f4009400f800a005c018800f02fa004c5688063014a16342e09156803b029c002400f800a42a400b803105ba018c053804322aa015417d8127003a17da004c00500b600c404d813700120e3404c8313029a12cc01f93a7033619ec00783a1003e025c00ec0bb12f5003e00282ed01360e340ef80f50ec217cc0544009800a016c004809b026e00c404c800f003a4e1425980b3004e2e4c00f876d00a241f438c4027800a03d404d81db026e17cc91a807506de07ac05383c1007a036a00ec00501ea003c04c805b0012026c0ed809f066e42a4ad3824b275e0d74440807d027a0ffc0af801d081207ac03180a7032e009c1cf94551b79) (q (ReplayFast.packedGroup 4 0x7a2005c0090016032c00b800100060044025400ba5460014abd8009002e000400e90a900160464257813e80170074004801700060c6432485c1001500760048017002b000403b8002801706142c680428003002c00040138032000c854903110023d6c042911080034a8c000401185c60132000c17d000a00040088009002e000c009957b013a049a000c0050022002400b8015000255ec00280bf095e12a46478d768003001400a80110012005c00080032152132416b957b000a469c6514015800a004400480170d3e0004abd806f22aa0292008c17d0012005c34f80030022004c1c883a880230014371802b001200042f9809f002e46640214009800a475c0028009071a000c02d801106260274022401180120e34001800501360e1c09b96470336039c1f840098016004400e8015000a004402d80092af6001402f80be803b0014008805b013e002407a8fab003a008a008c00500b6027c00480f50022028caf38b8d017e024c52e4011800a1dcc02d8009069a007c3478011010e048c35f80050cca386405f401187f2004200fc36b00090046002809f01ea004400ec35d2af606aa008c0052af62e32004c009001702bc0014009800a002c02d817d1f56002407a400b800a58640018801078a0014008834d231e000c400800b234e) (ReplayFast.packedGroup 3 0x28001000e000c0bb80152152003c09b91d70749000e00280070002000c8eb87730f0e05f400f821300ae03bc8544007800a475c002800900160054007804728aa001c001809d00b6000400c8053001a023c74d80de801700148eb80050012002c0008003002242a402d800f008e001ca2a86bf08de20041e0800d06fe0e241078229051900460be800500120004001801b05aa016c0088017012a499400985c12af6007200fd64700090076002800102f6591c0c04017800a000c000801b05aa129c00b80c1070e089a00bc00500024e9cb23846e8023001400082712c8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32412 : (runProg 6 (evenMask 217) (s32412,get4 s32412 0) p32412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h78 h82 h84 h86 h88 h92 h104 h106 h108
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7165 u108 108),(R u1 Z3 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4835,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1934,Z5507,Z1934,Z1934⟩,⟨(R u127 Z2846 127),(R Z6256 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z259,Z3758,(R Z7637 u92 92),Z259⟩,⟨(R Z1285 u81 81),Z4970,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2191,Z5599,Z2191,Z2191⟩,⟨(R u63 Z3031 63),Z6532,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u78 Z491 78),Z4064,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u78 Z491 78)⟩,⟨Z1497,Z5051,Z1497,Z1497⟩,⟨(R u78 Z2389 78),Z5750,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3210,(R (R Z6728 u68 68) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z705 78),Z4608,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1770,(R Z5405 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z5869,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z6930 u83 83),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7359 u83 83) u116 116),(R u65 Z32 65)⟩,⟨Z1064,Z4867,Z1064,Z1064⟩,⟨(R Z1971 u104 104),Z5529,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6324 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R Z7663 u92 92),(R u15 Z309 15)⟩,⟨(R u82 Z1319 82),Z4989,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2241,Z5648,Z2241,Z2241⟩,⟨Z3074,(R Z6584 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z531 15),(R Z4253 u86 86),(R Z7790 u108 108),(R u15 Z531 15)⟩,⟨Z1530,(R Z5326 u86 86),Z1530,Z1530⟩,⟨Z2467,Z5778,Z2467,Z2467⟩,⟨Z3229,(R (R Z6815 u68 68) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u78 Z723 78),Z4737,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1817,Z5425,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z5990 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3372,Z6984,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R (R Z7437 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z1129,Z4903,Z1129,Z1129⟩,⟨Z2029,Z5548,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6438 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3843,Z7689,(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,Z5008,Z1356,Z1356⟩,⟨Z2318,Z5679,Z2318,Z2318⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z6643 u40 40) u104 104) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z579,Z4377,(R (R (R Z7826 u40 40) u104 104) u108 108),Z579⟩,⟨Z1606,(R Z5348 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2521 49),Z5803,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4787 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5450,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨Z2768,(R Z6056 u92 92),Z2768,Z2768⟩,⟨Z3437,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z194,Z3703,(R Z7592 u108 108),Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4953,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2168 106),Z5575,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3001 106),(R Z6480 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R (R Z7717 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1407,Z5026,Z1407,Z1407⟩,⟨(R (R Z2373 u14 14) u42 42),Z5714,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3175,(R Z6684 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),Z4492,(R Z7852 u116 116),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5371 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5829,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4812,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1905,Z5476,Z1905,Z1905⟩,⟨(R Z2801 u86 86),(R Z6122 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3524,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z4846,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1944,Z5512,Z1944,Z1944⟩,⟨(R u127 Z2852 127),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u78 Z275 78),Z3762,(R Z7641 u92 92),(R u78 Z275 78)⟩,⟨Z1291,Z4975,Z1291,Z1291⟩,⟨Z2211,Z5606,Z2211,Z2211⟩,⟨Z3042,(R (R Z6543 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4080,(R (R Z7753 u40 40) u104 104),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1502,Z5055,Z1502,Z1502⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5757,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3216,(R Z6738 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u78 Z710 78),Z4676,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1796,(R Z5412 u86 86),Z1796,Z1796⟩,⟨Z2652,(R Z5954 u68 68),Z2652,Z2652⟩,⟨Z3324,Z6961,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4878,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1975,Z5533,Z1975,Z1975⟩,⟨(R u49 Z2927 49),(R Z6338 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R u79 Z328 79)⟩,⟨(R u82 Z1323 82),Z4993,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2250,Z5652,Z2250,Z2250⟩,⟨Z3085,(R Z6612 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z545 79),(R Z4273 u86 86),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u79 Z545 79)⟩,⟨Z1539,(R Z5330 u86 86),Z1539,Z1539⟩,⟨(R Z2478 u40 40),Z5782,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4741,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1822,Z5429,Z1822,Z1822⟩,⟨(R u113 Z2733 113),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3392,(R (R Z6994 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R (R Z7472 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z4940 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),Z5554,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2978,(R Z6450 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z382 88),Z3849,(R Z7694 u116 116),(R u88 Z382 88)⟩,⟨Z1366,Z5012,Z1366,Z1366⟩,⟨Z2342,Z5698,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R (R Z6648 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z585,Z4407,(R (R (R Z7830 u40 40) u104 104) u116 116),Z585⟩,⟨(R Z1630 u24 24),(R Z5352 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),Z5808,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z6855 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4791 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,Z5454,Z1873,Z1873⟩,⟨Z2775,Z6072,Z2775,Z2775⟩,⟨Z3465,(R Z7027 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3724,(R (R Z7612 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1241,Z4957,Z1241,Z1241⟩,⟨(R u106 Z2172 106),Z5579,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3005 106),(R Z6490 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z7727 u116 116),(R u65 Z447 65)⟩,⟨(R Z1418 u20 20),Z5033,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2377,Z5719,Z2377,Z2377⟩,⟨Z3191,Z6700,Z3191,Z3191⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4517,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1735,(R Z5378 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2572 113),Z5835,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),Z6891,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4816,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1917,Z5483,Z1917,Z1917⟩,⟨(R Z2805 u86 86),(R (R Z6142 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3531,Z7128,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z7341 u83 83) u92 92),(R u65 Z19 65)⟩,⟨Z1025,Z4855,Z1025,Z1025⟩,⟨Z1956,Z5519,Z1956,Z1956⟩,⟨(R Z2880 u40 40),(R Z6288 u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z286,Z3767,(R (R (R Z7645 u40 40) u92 92) u104 104),Z286⟩,⟨Z1298,Z4979,Z1298,Z1298⟩,⟨Z2229,Z5614,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R Z6552 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4104,(R Z7761 u108 108),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1509,(R Z5315 u86 86),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5762,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,(R Z6746 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u78 Z715 78),Z4696,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1800,(R Z5416 u86 86),Z1800,Z1800⟩,⟨(R Z2670 u20 20),(R Z5970 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3328,(R Z6971 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R (R Z7390 u83 83) u108 108),(R u1 Z44 1)⟩,⟨Z1085,Z4891,Z1085,Z1085⟩,⟨(R Z1999 u40 40),Z5538,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6402 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3827,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u79 Z340 79)⟩,⟨Z1333,Z4999,Z1333,Z1333⟩,⟨Z2260,Z5662,Z2260,Z2260⟩,⟨Z3092,(R (R Z6632 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),(R Z4283 u86 86),(R Z7810 u108 108),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5336 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2503 u108 108),Z5786,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4746,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1832,Z5440,Z1832,Z1832⟩,⟨(R u113 Z2745 113),(R Z6024 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3410,Z7000,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R (R (R Z7571 u40 40) u92 92) u104 104),Z152⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4944 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2110 106),Z5558,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),(R Z6464 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R (R Z7705 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5017,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6656 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z591,Z4416,Z7842,Z591⟩,⟨(R Z1655 u92 92),(R Z5360 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2532 113),Z5812,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),(R Z4797 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1892,Z5462,Z1892,Z1892⟩,⟨Z2779,Z6078,Z2779,Z2779⟩,⟨Z3501,(R Z7035 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3733,(R (R Z7616 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1260,Z4962,Z1260,Z1260⟩,⟨(R u106 Z2182 106),Z5583,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3009,(R (R Z6507 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z455,Z3883,Z7732,Z455⟩,⟨Z1455,Z5043,Z1455,Z1455⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5723,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3197,(R Z6713 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4559,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1750,(R Z5385 u86 86),Z1750,Z1750⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5856,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3296 127),Z6899,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4821,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1922,Z5496,Z1922,Z1922⟩,⟨(R u63 Z2814 63),(R Z6152 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3542,Z7143,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R Z7351 u83 83),(R u65 Z24 65)⟩,⟨Z1046,Z4863,Z1046,Z1046⟩,⟨Z1967,Z5523,Z1967,Z1967⟩,⟨(R (R Z2884 u24 24) u40 40),Z6312,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3774,(R Z7650 u92 92),Z300⟩,⟨Z1307,Z4983,Z1307,Z1307⟩,⟨(R Z2236 u108 108),Z5623,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),Z6564,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4109,Z7774,(R u15 Z517 15)⟩,⟨Z1518,(R Z5321 u86 86),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5774,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3225,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u78 Z719 78),Z4731,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1811,Z5420,Z1811,Z1811⟩,⟨Z2700,(R (R Z5982 u68 68) u92 92),Z2700,Z2700⟩,⟨Z3352,(R (R Z6979 u92 92) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3644,(R (R Z7396 u83 83) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4899,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),Z5542,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,(R Z7684 u92 92),(R u79 Z346 79)⟩,⟨Z1343,Z5003,Z1343,Z1343⟩,⟨(R Z2264 u42 42),Z5670,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z567,(R Z4307 u86 86),(R (R Z7822 u40 40) u104 104),Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),Z5792,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4750,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1843 u40 40),Z5444,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2757,Z6032,Z2757,Z2757⟩,⟨Z3417,Z7010,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3688,(R Z7583 u108 108),(R Z164 u20 20)⟩,⟨(R u88 Z1218 88),(R Z4949 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2116 106),Z5564,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2994 106),(R Z6470 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R (R (R Z7713 u40 40) u104 104) u108 108),(R u1 Z424 1)⟩,⟨Z1400,Z5021,Z1400,Z1400⟩,⟨Z2356,Z5709,Z2356,Z2356⟩,⟨(R u127 Z3163 127),Z6668,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4432,(R (R Z7847 u108 108) u116 116),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5364 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5816,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,Z4804,Z758,Z758⟩,⟨Z1897,Z5470,Z1897,Z1897⟩,⟨Z2790,(R Z6092 u116 116),Z2790,Z2790⟩,⟨Z3517,(R (R Z7075 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3745,(R Z7625 u108 108),(R u65 Z239 65)⟩,⟨Z1273,Z4966,Z1273,Z1273⟩,⟨(R (R u106 Z2186 106) u108 108),Z5587,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3018,Z6520,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u42 42),(R Z4057 u86 86),Z7739,(R Z483 u42 42)⟩,⟨Z1478,Z5047,Z1478,Z1478⟩,⟨(R u106 Z2385 106),Z5740,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3201,(R Z6720 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4579,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1755 106),(R Z5389 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2596 49),Z5860,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3300 127),(R Z6922 u83 83),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4825,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,Z5503,Z1930,Z1930⟩,⟨(R u63 Z2826 63),(R Z6236 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3559,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R Z7320 u83 83) u92 92),(R u1 Z4 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4836,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1941,Z5508,Z1941,Z1941⟩,⟨(R u127 Z2847 127),(R Z6260 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z263,Z3759,(R (R Z7638 u92 92) u108 108),Z263⟩,⟨(R Z1286 u81 81),Z4971,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2192,Z5600,Z2192,Z2192⟩,⟨(R u63 Z3035 63),Z6536,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4068,(R (R Z7750 u40 40) u104 104),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1499,Z5052,Z1499,Z1499⟩,⟨(R u78 Z2390 78),Z5751,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3211,(R Z6729 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z706 78),Z4628,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1782,(R Z5406 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2632 113),Z5870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R Z6931 u83 83),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3617,(R (R Z7365 u83 83) u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨Z1065,Z4873,Z1065,Z1065⟩,⟨(R Z1972 u104 104),Z5530,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2912,Z6326,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z3799,(R (R Z7664 u92 92) u116 116),(R u15 Z315 15)⟩,⟨Z1320,Z4990,Z1320,Z1320⟩,⟨Z2247,Z5649,Z2247,Z2247⟩,⟨Z3079,Z6596,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z539 79),(R Z4255 u86 86),(R Z7795 u116 116),(R u79 Z539 79)⟩,⟨(R u78 Z1532 78),(R Z5327 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2475 u40 40),Z5779,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3232 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4738,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨(R u113 Z2727 113),(R Z5992 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3375,(R (R Z6985 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R (R Z7446 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1141,(R Z4937 u86 86),Z1141,Z1141⟩,⟨Z2083,Z5549,Z2083,Z2083⟩,⟨Z2961,Z6442,Z2961,Z2961⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3845,(R (R Z7690 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1357,Z5009,Z1357,Z1357⟩,⟨Z2319,Z5685,Z2319,Z2319⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z6644 u40 40) u104 104) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z580,Z4384,(R (R (R Z7827 u40 40) u104 104) u116 116),Z580⟩,⟨(R Z1627 u24 24),(R Z5349 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2524 49),Z5805,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4788 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5451,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2769,Z6060,Z2769,Z2769⟩,⟨Z3439,(R (R Z7020 u40 40) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3716,(R Z7594 u116 116),(R u1 Z199 1)⟩,⟨Z1235,Z4954,Z1235,Z1235⟩,⟨(R u106 Z2169 106),Z5576,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3002,(R (R Z6482 u92 92) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R (R Z7724 u108 108) u116 116),(R u65 Z440 65)⟩,⟨Z1410,Z5027,Z1410,Z1410⟩,⟨(R (R Z2374 u14 14) u42 42),Z5715,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3177,(R Z6686 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z631 15),Z4500,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1712,(R Z5372 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z5830,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z6885 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4813,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1906,Z5477,Z1906,Z1906⟩,⟨(R Z2802 u86 86),Z6126,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3525,(R (R Z7121 u40 40) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R (R Z7337 u83 83) u92 92),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),Z4847,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1948 u40 40),Z5515,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2855,(R Z6272 u83 83),Z2855,Z2855⟩⟩,⟨⟨Z277,Z3763,(R Z7642 u92 92),Z277⟩,⟨Z1292,Z4976,Z1292,Z1292⟩,⟨Z2212,Z5607,Z2212,Z2212⟩,⟨(R u127 Z3045 127),(R (R Z6544 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4084,Z7757,(R u106 Z500 106)⟩,⟨Z1504,Z5056,Z1504,Z1504⟩,⟨(R u78 Z2394 78),Z5758,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3217,(R Z6739 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u78 Z711 78),Z4680,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1797,(R Z5413 u86 86),Z1797,Z1797⟩,⟨Z2658,(R Z5956 u68 68),Z2658,Z2658⟩,⟨Z3325,(R Z6966 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4879,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1976 u104 104),Z5534,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2929 49),Z6342,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3814,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u79 Z331 79)⟩,⟨Z1324,Z4994,Z1324,Z1324⟩,⟨Z2251,Z5653,Z2251,Z2251⟩,⟨Z3086,Z6622,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4275 u86 86),(R (R Z7801 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u78 Z1542 78),(R Z5331 u86 86),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2479 u40 40),Z5783,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4742,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1826,Z5430,Z1826,Z1826⟩,⟨(R u113 Z2738 113),(R Z6008 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3395,Z6995,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R Z7479 u108 108),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R Z4941 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),Z5555,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6452 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z3854,Z7695,(R u88 Z393 88)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5013,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2343,Z5700,Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R (R Z6650 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z587,Z4408,(R (R (R Z7831 u40 40) u104 104) u116 116),Z587⟩,⟨(R Z1631 u24 24),(R Z5353 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2528 113),Z5809,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4793 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1874,Z5455,Z1874,Z1874⟩,⟨Z2776,(R (R Z6074 u40 40) u104 104),Z2776,Z2776⟩,⟨Z3467,(R (R Z7028 u108 108) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3725,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u1 Z213 1)⟩,⟨Z1254,Z4958,Z1254,Z1254⟩,⟨(R u106 Z2179 106),Z5580,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3006,(R Z6492 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),Z3880,Z7728,(R u65 Z449 65)⟩,⟨(R Z1419 u20 20),Z5034,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u78 Z2378 78),Z5720,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3194,(R Z6702 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4519,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1736 u42 42),(R Z5379 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2573 113),Z5837,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4817,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1918,Z5486,Z1918,Z1918⟩,⟨Z2806,(R (R Z6143 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3534,(R (R Z7130 u40 40) u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R (R Z7342 u83 83) u92 92),(R u65 Z20 65)⟩,⟨Z1026,Z4857,Z1026,Z1026⟩,⟨Z1957,Z5520,Z1957,Z1957⟩,⟨(R Z2881 u24 24),(R Z6292 u83 83),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u78 Z288 78),Z3769,(R (R Z7647 u92 92) u108 108),(R u78 Z288 78)⟩,⟨Z1300,Z4980,Z1300,Z1300⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6556,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4105,(R Z7762 u108 108),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1511,(R Z5316 u86 86),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5764,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3222,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u78 Z716 78),Z4704,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1801,(R Z5417 u86 86),Z1801,Z1801⟩,⟨(R Z2671 u20 20),(R Z5972 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3335,(R Z6972 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7391 u83 83) u108 108),(R u65 Z66 65)⟩,⟨Z1086,Z4892,Z1086,Z1086⟩,⟨(R Z2001 u40 40),Z5539,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R Z6404 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R (R Z7675 u92 92) u116 116),(R u79 Z341 79)⟩,⟨(R u82 Z1334 82),Z5000,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2261,Z5663,Z2261,Z2261⟩,⟨Z3093,(R (R (R Z6633 u40 40) u104 104) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R Z4291 u86 86),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5337 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),Z5787,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4747,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1833,Z5441,Z1833,Z1833⟩,⟨Z2750,(R Z6026 u68 68),Z2750,Z2750⟩,⟨Z3412,Z7001,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z154,Z3682,(R Z7574 u92 92),Z154⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4946 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2112 106),Z5561,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2990 u42 42),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,Z7708,(R u1 Z411 1)⟩,⟨Z1395,Z5018,Z1395,Z1395⟩,⟨Z2348,Z5705,Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z6660,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4417,(R Z7844 u108 108),(R (R Z612 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z5813,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4798 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1893,Z5463,Z1893,Z1893⟩,⟨Z2781,Z6080,Z2781,Z2781⟩,⟨Z3503,Z7036,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3735,(R (R Z7617 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1262,Z4963,Z1262,Z1262⟩,⟨(R (R u106 Z2183 106) u108 108),Z5584,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3010 106),(R (R Z6508 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z459,Z3884,Z7733,Z459⟩,⟨Z1456,Z5044,Z1456,Z1456⟩,⟨Z2382,Z5724,Z2382,Z2382⟩,⟨Z3198,(R (R Z6715 u68 68) u83 83),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),Z4568,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1751,(R Z5386 u86 86),Z1751,Z1751⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5857,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3297 127),(R Z6919 u83 83),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4822,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,Z5497,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6158 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3543,(R (R Z7145 u40 40) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7352 u83 83),(R u65 Z25 65)⟩,⟨Z1048,Z4864,Z1048,Z1048⟩,⟨Z1968,Z5524,Z1968,Z1968⟩,⟨(R (R Z2885 u24 24) u40 40),Z6320,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3793,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u15 Z302 15)⟩,⟨(R Z1310 u18 18),Z4985,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2237 u108 108),Z5624,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),Z6566,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4111,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u15 Z518 15)⟩,⟨(R Z1525 u14 14),(R Z5322 u86 86),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5775,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3226,(R Z6808 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u78 Z720 78),Z4732,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1812,Z5421,Z1812,Z1812⟩,⟨(R u49 Z2705 49),(R (R Z5984 u68 68) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3355,(R Z6980 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R Z7397 u83 83),(R u65 Z70 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z4900,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),Z5545,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z3832,(R (R Z7685 u92 92) u116 116),Z349⟩,⟨Z1349,Z5004,Z1349,Z1349⟩,⟨(R Z2266 u42 42),Z5671,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6639 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z569,Z4361,(R (R (R Z7823 u40 40) u104 104) u108 108),Z569⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z5794,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4784 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5445,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2761,(R Z6040 u83 83),Z2761,Z2761⟩,⟨Z3418,(R (R Z7016 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3697,Z7586,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4950 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2125,Z5565,Z2125,Z2125⟩,⟨Z2995,(R Z6472 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R (R Z7714 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1401,Z5023,Z1401,Z1401⟩,⟨Z2362,Z5711,Z2362,Z2362⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4448,(R Z7849 u116 116),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5365 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z5824,Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4807,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1899,Z5471,Z1899,Z1899⟩,⟨Z2791,Z6096,Z2791,Z2791⟩,⟨Z3519,(R (R Z7100 u40 40) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z244,Z3746,(R Z7633 u92 92),Z244⟩,⟨Z1274,Z4967,Z1274,Z1274⟩,⟨(R u106 Z2187 106),Z5595,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3024 63),(R Z6522 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4059 u86 86),(R (R Z7741 u40 40) u104 104),(R (R Z484 u14 14) u42 42)⟩,⟨Z1491,Z5048,Z1491,Z1491⟩,⟨(R u106 Z2386 106),Z5741,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3202,(R (R (R Z6724 u40 40) u68 68) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u78 Z702 78),Z4584,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u106 Z1756 106),(R Z5394 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2597 49),Z5862,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4827,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,Z5504,Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R Z6244 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3560,(R (R Z7156 u40 40) u104 104),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R (R Z7325 u40 40) u83 83) u104 104),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4837,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1942,Z5510,Z1942,Z1942⟩,⟨(R u127 Z2849 127),(R Z6264 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z270,Z3760,(R Z7639 u92 92),Z270⟩,⟨(R Z1287 u81 81),Z4973,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2197,Z5604,Z2197,Z2197⟩,⟨(R u63 Z3036 63),Z6540,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u78 Z496 78),Z4072,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u78 Z496 78)⟩,⟨Z1500,Z5053,Z1500,Z1500⟩,⟨(R u106 Z2391 106),Z5752,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3212,(R Z6730 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u78 Z708 78),Z4636,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1788,(R Z5409 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z5871,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3321,(R (R Z6939 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z35⟩,⟨(R (R Z1070 u81 81) u86 86),Z4874,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1973 u104 104),Z5531,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6332 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3800,(R Z7665 u92 92),(R u15 Z318 15)⟩,⟨Z1321,Z4991,Z1321,Z1321⟩,⟨Z2248,Z5650,Z2248,Z2248⟩,⟨Z3080,(R (R Z6603 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z543 79),(R Z4257 u86 86),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u79 Z543 79)⟩,⟨(R u78 Z1536 78),(R Z5328 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2476 u40 40),Z5780,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4739,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1820,Z5427,Z1820,Z1820⟩,⟨(R u113 Z2731 113),(R Z6000 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3378,Z6990,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z4938 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,Z5550,Z2096,Z2096⟩,⟨Z2965,Z6444,Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3847,(R Z7692 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1362,Z5010,Z1362,Z1362⟩,⟨Z2321,Z5693,Z2321,Z2321⟩,⟨Z3124,(R (R Z6645 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z581,Z4400,(R (R Z7828 u40 40) u104 104),Z581⟩,⟨(R Z1628 u24 24),(R Z5350 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2525 113),Z5806,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4789 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5452,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2773,Z6062,Z2773,Z2773⟩,⟨Z3460,(R (R Z7021 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3719,(R Z7602 u116 116),(R u1 Z200 1)⟩,⟨Z1236,Z4955,Z1236,Z1236⟩,⟨(R u106 Z2170 106),Z5577,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),(R Z6486 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R Z7725 u108 108),(R u65 Z441 65)⟩,⟨Z1413,Z5028,Z1413,Z1413⟩,⟨(R u106 Z2375 106),Z5716,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3182,(R Z6688 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z632 15),Z4508,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1733 u42 42),(R Z5373 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2547 49),Z5832,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),Z6888,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4814,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z5479,Z1911,Z1911⟩,⟨(R Z2803 u86 86),Z6130,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3527,(R Z7123 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R (R Z7339 u83 83) u92 92),(R u1 Z12 1)⟩,⟨(R Z941 u20 20),Z4849,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1950 u40 40),Z5517,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2859,(R (R Z6276 u83 83) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z282 78),Z3764,(R Z7643 u92 92),(R u78 Z282 78)⟩,⟨Z1294,Z4977,Z1294,Z1294⟩,⟨Z2214,Z5608,Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z6546,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4092,(R Z7759 u108 108),(R u106 Z501 106)⟩,⟨Z1505,(R Z5313 u86 86),Z1505,Z1505⟩,⟨Z2401,Z5759,Z2401,Z2401⟩,⟨Z3218,(R (R (R Z6741 u40 40) u68 68) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u78 Z712 78),Z4688,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1798,(R Z5414 u86 86),Z1798,Z1798⟩,⟨Z2664,(R Z5958 u68 68),Z2664,Z2664⟩,⟨Z3326,(R Z6968 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u1 Z40 1)⟩,⟨(R Z1075 u81 81),Z4881,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1977,Z5536,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6344,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u79 Z334 79)⟩,⟨(R u82 Z1331 82),Z4997,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2252,Z5654,Z2252,Z2252⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),(R Z4277 u86 86),(R (R Z7802 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u78 Z1545 78),(R Z5334 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5784,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4743,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1827,Z5432,Z1827,Z1827⟩,⟨(R u113 Z2743 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3397,(R Z6996 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3672,(R (R Z7480 u108 108) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1181 u83 83),(R Z4942 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2107 u42 42),Z5556,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2987,(R Z6454 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3855,(R Z7700 u108 108),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5015,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2344,Z5702,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,Z4409,(R (R Z7832 u40 40) u104 104),Z588⟩,⟨(R u88 Z1646 88),(R Z5354 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2530 113),Z5810,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4794 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1879,Z5456,Z1879,Z1879⟩,⟨Z2777,(R (R Z6075 u40 40) u104 104),Z2777,Z2777⟩,⟨Z3498,(R Z7029 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3726,(R (R Z7614 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1257,Z4960,Z1257,Z1257⟩,⟨(R u106 Z2180 106),Z5581,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3007 106),Z6494,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R Z7730 u116 116),(R u65 Z450 65)⟩,⟨Z1447,Z5035,Z1447,Z1447⟩,⟨(R u106 Z2379 106),Z5721,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3195,(R Z6706 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4548,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1737 u42 42),(R Z5380 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5853,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3294 127),(R Z6896 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4818,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1919,Z5494,Z1919,Z1919⟩,⟨(R u63 Z2808 63),(R (R Z6144 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3536,(R Z7134 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R (R (R Z7346 u40 40) u83 83) u104 104),(R u65 Z21 65)⟩,⟨Z1038,Z4860,Z1038,Z1038⟩,⟨Z1959,Z5521,Z1959,Z1959⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6302 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u78 Z291 78),Z3771,(R Z7648 u92 92),(R u78 Z291 78)⟩,⟨Z1301,Z4981,Z1301,Z1301⟩,⟨Z2231,Z5616,Z2231,Z2231⟩,⟨(R u127 Z3057 127),(R Z6558 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4107,(R Z7766 u116 116),Z512⟩,⟨Z1513,(R Z5318 u86 86),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5765,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3223,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u78 Z717 78),Z4716,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1808,Z5418,Z1808,Z1808⟩,⟨(R Z2672 u20 20),(R Z5978 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3341,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3641,(R (R Z7392 u83 83) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1096,Z4894,Z1096,Z1096⟩,⟨(R Z2002 u40 40),Z5540,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R (R Z7682 u92 92) u116 116),(R u79 Z343 79)⟩,⟨(R Z1337 u92 92),Z5001,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2262,Z5668,Z2262,Z2262⟩,⟨Z3094,(R (R (R Z6634 u40 40) u104 104) u108 108),Z3094,Z3094⟩⟩,⟨⟨Z562,(R Z4300 u86 86),(R (R Z7819 u40 40) u104 104),Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5338 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5788,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3249 127),(R Z6829 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4748,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1834,Z5442,Z1834,Z1834⟩,⟨Z2753,(R Z6028 u68 68),Z2753,Z2753⟩,⟨Z3413,Z7007,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z159,Z3684,(R (R Z7575 u92 92) u116 116),Z159⟩,⟨(R u88 Z1216 88),(R Z4947 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2113 106),Z5562,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2991 u42 42),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,Z7710,(R u1 Z414 1)⟩,⟨Z1397,Z5019,Z1397,Z1397⟩,⟨Z2350,Z5707,Z2350,Z2350⟩,⟨(R u127 Z3154 127),(R Z6662 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4419,(R Z7845 u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z5814,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4799,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,Z5465,Z1894,Z1894⟩,⟨Z2782,(R Z6084 u108 108),Z2782,Z2782⟩,⟨Z3505,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3739,(R Z7623 u108 108),(R u65 Z232 65)⟩,⟨Z1264,Z4964,Z1264,Z1264⟩,⟨(R (R u106 Z2184 106) u108 108),Z5585,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u106 Z3011 106),Z6510,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z3885,(R (R Z7734 u40 40) u104 104),(R (R Z481 u14 14) u42 42)⟩,⟨Z1470,Z5045,Z1470,Z1470⟩,⟨(R u78 Z2383 78),Z5730,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3199,(R Z6718 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),Z4576,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1752 106),(R Z5387 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2594,Z5858,Z2594,Z2594⟩,⟨(R u127 Z3298 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4823,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨(R u63 Z2820 63),Z6162,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3553,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u65 Z28 65)⟩,⟨Z1049,Z4865,Z1049,Z1049⟩,⟨Z1969,Z5527,Z1969,Z1969⟩,⟨(R u88 Z2889 88),(R (R Z6322 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3794,(R (R Z7657 u92 92) u116 116),(R u15 Z305 15)⟩,⟨Z1311,Z4987,Z1311,Z1311⟩,⟨(R Z2238 u108 108),Z5630,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3068,Z6568,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),Z4116,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z519 15)⟩,⟨Z1527,(R Z5323 u86 86),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5776,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3227,(R Z6809 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u78 Z721 78),(R Z4735 u86 86),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1813,Z5422,Z1813,Z1813⟩,⟨(R u49 Z2706 49),(R Z5986 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3357,(R Z6981 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3649,(R (R Z7416 u40 40) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1100 u24 24),Z4901,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2027 u104 104),Z5546,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6432 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z3837,(R Z7687 u92 92),Z353⟩,⟨Z1350,Z5006,Z1350,Z1350⟩,⟨Z2300,Z5676,Z2300,Z2300⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6640 u40 40) u104 104),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z573,Z4363,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5342 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z5795,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z6837 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4785 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5448,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2766,Z6044,Z2766,Z2766⟩,⟨Z3420,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3699,Z7588,(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4951 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2135,Z5573,Z2135,Z2135⟩,⟨(R u106 Z2997 106),(R (R Z6474 u92 92) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z429,Z3873,(R (R (R Z7715 u40 40) u104 104) u116 116),Z429⟩,⟨Z1404,Z5024,Z1404,Z1404⟩,⟨(R Z2369 u42 42),Z5712,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3165 127),(R Z6676 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4456,(R Z7850 u116 116),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5369 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z5826,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4810,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1900,Z5472,Z1900,Z1900⟩,⟨Z2793,Z6100,Z2793,Z2793⟩,⟨Z3521,(R Z7102 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z247,Z3747,(R Z7634 u92 92),Z247⟩,⟨(R Z1282 u81 81),Z4968,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5596,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6526,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4061,Z7742,(R (R Z485 u14 14) u42 42)⟩,⟨Z1494,Z5049,Z1494,Z1494⟩,⟨(R u106 (R u78 Z2387 78) 106),Z5746,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3203,(R Z6725 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z703 78),Z4585,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1761,(R Z5395 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2598 49),Z5863,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R (R Z6927 u83 83) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4832,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,Z5505,Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R (R Z6248 u83 83) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3563,(R (R Z7157 u40 40) u104 104),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R (R Z7332 u83 83) u92 92),(R u1 Z6 1)⟩,⟨Z935,Z4839,Z935,Z935⟩,⟨Z1943,Z5511,Z1943,Z1943⟩,⟨(R u127 Z2850 127),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z272 u14 14),Z3761,(R (R Z7640 u92 92) u116 116),(R Z272 u14 14)⟩,⟨Z1288,Z4974,Z1288,Z1288⟩,⟨Z2210,Z5605,Z2210,Z2210⟩,⟨(R u63 Z3037 63),(R (R Z6542 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u78 Z497 78),Z4076,(R (R Z7752 u40 40) u104 104),(R u78 Z497 78)⟩,⟨Z1501,Z5054,Z1501,Z1501⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5755,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3214,(R Z6737 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u78 Z709 78),Z4644,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1789,(R Z5410 u86 86),Z1789,Z1789⟩,⟨(R (R Z2645 u83 83) u116 116),Z5872,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3323,Z6960,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u1 Z36 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4875,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1974 u104 104),Z5532,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2921 49),Z6336,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u15 Z320 15)⟩,⟨(R u82 Z1322 82),Z4992,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2249,Z5651,Z2249,Z2249⟩,⟨Z3083,(R (R Z6604 u40 40) u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z544 79),(R Z4259 u86 86),(R (R Z7799 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R u78 Z1538 78),(R Z5329 u86 86),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2477,Z5781,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4740,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,Z5428,Z1821,Z1821⟩,⟨(R u113 Z2732 113),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3380,Z6992,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z4939 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2102,Z5553,Z2102,Z2102⟩,⟨Z2966,Z6448,Z2966,Z2966⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3848,Z7693,(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,Z5011,Z1364,Z1364⟩,⟨Z2326,Z5697,Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R (R Z6647 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z582,Z4405,(R (R Z7829 u40 40) u104 104),Z582⟩,⟨Z1629,(R Z5351 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2526 113),Z5807,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4790 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨Z2774,Z6064,Z2774,Z2774⟩,⟨Z3464,Z7025,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3721,Z7611,(R u1 Z201 1)⟩,⟨Z1238,Z4956,Z1238,Z1238⟩,⟨(R u106 Z2171 106),Z5578,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3004,(R Z6488 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R Z7726 u108 108),(R u65 Z446 65)⟩,⟨(R Z1415 u20 20),Z5032,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2376,Z5717,Z2376,Z2376⟩,⟨Z3185,Z6696,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z634 15),Z4516,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1734 u42 42),(R Z5376 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2549 49),Z5833,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),(R Z6889 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4815,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1913,Z5480,Z1913,Z1913⟩,⟨(R Z2804 u86 86),Z6132,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3528,Z7126,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u1 Z18 1)⟩,⟨Z1023,Z4850,Z1023,Z1023⟩,⟨Z1955,Z5518,Z1955,Z1955⟩,⟨Z2860,(R Z6280 u83 83),Z2860,Z2860⟩⟩,⟨⟨(R u78 Z284 78),Z3765,(R Z7644 u92 92),(R u78 Z284 78)⟩,⟨Z1295,Z4978,Z1295,Z1295⟩,⟨Z2215,Z5613,Z2215,Z2215⟩,⟨(R u127 Z3050 127),Z6548,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4100,(R (R Z7760 u108 108) u116 116),(R u78 Z502 78)⟩,⟨Z1507,(R Z5314 u86 86),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5760,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,(R (R Z6745 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u78 Z714 78),Z4692,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1799,(R Z5415 u86 86),Z1799,Z1799⟩,⟨(R Z2669 u20 20),(R Z5960 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3327,Z6969,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R (R (R Z7389 u83 83) u108 108) u116 116),(R u1 Z42 1)⟩,⟨Z1084,Z4890,Z1084,Z1084⟩,⟨Z1990,Z5537,Z1990,Z1990⟩,⟨Z2935,Z6348,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z335 79),Z3826,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u79 Z335 79)⟩,⟨(R u82 Z1332 82),Z4998,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2259,Z5661,Z2259,Z2259⟩,⟨Z3091,(R (R Z6631 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),(R Z4279 u86 86),Z7806,(R u79 Z555 79)⟩,⟨(R Z1548 u86 86),(R Z5335 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5785,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3244 63),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4745,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,Z5439,Z1828,Z1828⟩,⟨(R u113 Z2744 113),(R Z6022 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3399,(R Z6998 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3677,(R Z7567 u92 92),Z146⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4943 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2108 u42 42),Z5557,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6456 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z406,Z3858,(R Z7702 u116 116),Z406⟩,⟨(R Z1390 u92 92),Z5016,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2345,Z5703,Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R Z6652 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z590,Z4411,(R Z7836 u108 108),Z590⟩,⟨(R u88 Z1647 88),(R Z5359 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2531 113),Z5811,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4795 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,Z5460,Z1885,Z1885⟩,⟨Z2778,(R (R Z6076 u40 40) u104 104),Z2778,Z2778⟩,⟨Z3500,(R Z7030 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3729,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z225 65)⟩,⟨Z1259,Z4961,Z1259,Z1259⟩,⟨(R u106 Z2181 106),Z5582,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3008 106),(R (R Z6506 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R Z7731 u116 116),(R u65 Z452 65)⟩,⟨Z1452,Z5042,Z1452,Z1452⟩,⟨(R u106 Z2380 106),Z5722,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3196,Z6712,Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4557,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u106 Z1749 106),(R Z5381 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2575 113),Z5855,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R Z6898 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4820,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1920,Z5495,Z1920,Z1920⟩,⟨(R u63 Z2811 63),Z6146,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3538,(R Z7142 u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R Z7348 u83 83) u108 108),(R u65 Z23 65)⟩,⟨Z1039,Z4862,Z1039,Z1039⟩,⟨Z1960,Z5522,Z1960,Z1960⟩,⟨(R (R Z2883 u24 24) u40 40),Z6310,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z296 u86 86),Z3773,(R (R Z7649 u92 92) u116 116),(R Z296 u86 86)⟩,⟨Z1304,Z4982,Z1304,Z1304⟩,⟨Z2235,Z5621,Z2235,Z2235⟩,⟨(R u127 Z3061 127),Z6562,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4108,(R Z7767 u116 116),(R u15 Z513 15)⟩,⟨Z1515,(R Z5319 u86 86),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5767,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3224,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u78 Z718 78),Z4720,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1809,Z5419,Z1809,Z1809⟩,⟨(R Z2673 u20 20),(R Z5980 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3351,(R (R Z6977 u92 92) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7394 u83 83),(R u65 Z68 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4898,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2015,Z5541,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R Z7683 u92 92),(R u79 Z344 79)⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨(R Z2263 u42 42),Z5669,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3096,(R (R (R Z6635 u40 40) u104 104) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z565,(R Z4305 u86 86),(R (R (R Z7820 u40 40) u104 104) u116 116),Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z5791,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4749,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1838,Z5443,Z1838,Z1838⟩,⟨Z2756,Z6030,Z2756,Z2756⟩,⟨Z3415,(R (R Z7009 u40 40) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3686,(R (R Z7581 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R u88 Z1217 88),(R Z4948 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2115 106),Z5563,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2992,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R (R Z7712 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1398,Z5020,Z1398,Z1398⟩,⟨Z2351,Z5708,Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6666,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4428,(R (R Z7846 u108 108) u116 116),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5363 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z5815,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4801,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,Z5468,Z1896,Z1896⟩,⟨Z2787,Z6088,Z2787,Z2787⟩,⟨Z3506,(R (R Z7063 u83 83) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3742,(R (R Z7624 u108 108) u116 116),(R u65 Z237 65)⟩,⟨Z1265,Z4965,Z1265,Z1265⟩,⟨(R (R u106 Z2185 106) u108 108),Z5586,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3013,(R Z6513 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z3886,(R Z7736 u108 108),(R (R Z482 u14 14) u42 42)⟩,⟨Z1471,Z5046,Z1471,Z1471⟩,⟨(R u78 Z2384 78),Z5739,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3200,(R (R Z6719 u68 68) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4577,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1753 106),(R Z5388 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2595 49),Z5859,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3299 127),(R Z6921 u83 83),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4824,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1929,Z5501,Z1929,Z1929⟩,⟨(R u63 Z2824 63),Z6164,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3555,(R (R Z7154 u40 40) u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R (R Z7357 u83 83) u108 108),(R u65 Z30 65)⟩,⟨Z1063,Z4866,Z1063,Z1063⟩,⟨Z1970,Z5528,Z1970,Z1970⟩,⟨(R u88 Z2900 88),(R (R Z6323 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3795,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),Z4988,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2240 u108 108),Z5647,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,(R (R Z6576 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),Z4120,(R (R Z7788 u108 108) u116 116),(R u15 Z524 15)⟩,⟨(R u78 Z1529 78),(R Z5325 u86 86),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2454,Z5777,Z2454,Z2454⟩,⟨Z3228,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u78 Z722 78),Z4736,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1815,Z5423,Z1815,Z1815⟩,⟨(R u49 Z2707 49),(R Z5988 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3359,Z6982,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R (R (R Z7427 u40 40) u92 92) u104 104),Z88⟩,⟨(R (R Z1102 u18 18) u24 24),Z4902,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2028 u104 104),Z5547,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6436,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z3842,Z7688,Z354⟩,⟨Z1351,Z5007,Z1351,Z1351⟩,⟨Z2303,Z5677,Z2303,Z2303⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z6642 u40 40) u104 104) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z574,Z4364,(R (R (R Z7825 u40 40) u104 104) u108 108),Z574⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5343 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z5802,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R Z6839 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4786 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5449,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2767,Z6052,Z2767,Z2767⟩,⟨Z3434,(R (R Z7018 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3701,(R (R Z7590 u40 40) u104 104),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4952,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2167 106),Z5574,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2998,(R (R Z6476 u92 92) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R (R Z7716 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1406,Z5025,Z1406,Z1406⟩,⟨(R (R Z2370 u14 14) u42 42),Z5713,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u127 Z3166 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4464,Z7851,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5370 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z5828,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4811,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1901,Z5475,Z1901,Z1901⟩,⟨Z2796,Z6110,Z2796,Z2796⟩,⟨Z3522,(R Z7107 u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z250,Z3756,(R (R (R Z7636 u40 40) u92 92) u104 104),Z250⟩,⟨(R Z1283 u81 81),Z4969,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2189,Z5598,Z2189,Z2189⟩,⟨(R u63 Z3030 63),Z6528,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u78 Z486 78),Z4063,(R (R Z7748 u40 40) u104 104),(R u78 Z486 78)⟩,⟨Z1496,Z5050,Z1496,Z1496⟩,⟨Z2388,Z5748,Z2388,Z2388⟩,⟨Z3208,(R (R Z6726 u68 68) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z704 78),Z4587,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1765,(R Z5404 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2609 49),Z5864,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3318,(R (R Z6929 u83 83) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),Z4834,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1933,Z5506,Z1933,Z1933⟩,⟨(R u127 Z2840 127),(R Z6252 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3564,(R (R Z7164 u108 108) u116 116),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32412 ok32412)
