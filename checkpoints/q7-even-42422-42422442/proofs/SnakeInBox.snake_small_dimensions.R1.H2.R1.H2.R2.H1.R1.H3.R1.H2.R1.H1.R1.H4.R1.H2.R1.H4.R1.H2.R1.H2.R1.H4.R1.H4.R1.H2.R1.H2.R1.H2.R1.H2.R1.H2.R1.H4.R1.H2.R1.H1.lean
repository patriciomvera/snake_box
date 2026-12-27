import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s31667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 17181491270) (lf 57349)) (node (lf 99517145063557) (lf 810743601377476654) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736542807803314182) (lf 9371765736944066543656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876131) (lf 140754334285892) (lf 1876131) (lf 1876131))) (node (node (lf 9740205138888510980100) (lf 3522871) (lf 9076770969544670511172) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 1080973869248479299) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 8265042160611307880494) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 130851011411976) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222795) (lf 3162479) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 6641611572038928285712) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 1008918473160097856) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943791) (lf 1153049057351761932) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642899) (lf 774708756574732316) (lf 14429642899) (lf 14429642899)) (node (lf 1564861) (lf 6715389547731715719196) (lf 1564861) (lf 1564861)) (node (lf 1843417) (lf 9933119508) (lf 1843417) (lf 1843417)) (node (lf 1112522164304265398) (lf 7969822192339821985828) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597587) (lf 3260685) (lf 17181769832) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 918833285130903604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 9371909852132142661672) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 1130537661385048152) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454313395251101828) (lf 3260741) (lf 1153049061244076102) (lf 7379454313395251101828)) (node (lf 1062952877763625100) (lf 1008923970718318659) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 963869282075672628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930667) (lf 7674737322161552801800) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 9371756716550672252944) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832836805) (lf 8265105225299742343240) (lf 14832836805) (lf 14832836805)) (node (lf 132507192107217) (lf 8560036929110215540756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416360585) (lf 918820090991370268) (lf 12416360585) (lf 12416360585)) (node (lf 4094074925) (lf 9371729701549977747484) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 1693418338057388088) (lf 8707908128071660404772) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 7969885253729721565240) (lf 13221568645)) (node (lf 57727112241161) (lf 1008913531129298998) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 900814488306450476) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 140754334629998) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3211601) (lf 9076897081329353392216) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 1144052852273938499) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855843971214) (lf 9371954894725486215220) (lf 130855843971214) (lf 130855843971214)) (node (lf 139104127639725) (lf 1153051256106614792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 702640711203520528) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7527172381168909221904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 9372081019704308629600) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 9002749780780306956310) (lf 16443662515) (lf 16443662515))) (node (node (lf 120956816359564) (lf 783718705078321192) (lf 120956816359564) (lf 120956816359564)) (node (lf 8523358271) (lf 900805692213428252) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 16845832248) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 9076626837863919976486) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 9003074058645175894072) (lf 2617434119)) (node (lf 128105521160329) (lf 123158389325888) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 810743594733699118) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 3490145) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 7379454313390888255504) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716473473078722576) (lf 8265105215404137693238) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856929839) (lf 129751768203276) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1286293) (lf 918813493921603600) (lf 1286293) (lf 1286293)) (node (lf 4362543145) (lf 9371954874934276915216) (lf 4362543145) (lf 4362543145)) (node (lf 972895731106496662) (lf 1130538755527983112) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 1144006675268616232) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 9371864809538799108124) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 1130517868027969592) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358953151) (lf 17181376568) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 130855843250256) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 107214061174830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 1144006672785080360) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 1130537660177088582) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152083120300036) (lf 3522875) (lf 1153049061109858372) (lf 9740205152083120300036)) (node (lf 11068532857727317475340) (lf 1144024267454660680) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 9298122879135705120814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 7674674271766769500168) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 7895990169053459496976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609772716176) (lf 1008923970718318656) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718383) (lf 90169483231246) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 14429905047) (lf 14429905047)) (node (lf 1564851) (lf 8264916049926136627228) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 1130512368053829652) (lf 761939) (lf 761939)) (node (lf 7986913369) (lf 9076626836764408348708) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 135255903092846) (lf 1409359877)) (node (lf 127005875314855) (lf 100066497396790) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 783720897457799212) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 140754334449752) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3211591) (lf 9076770976141740277840) (lf 11476770955)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 1144013269854847028) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930637) (lf 9076689871766028861448) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936828446616682632) (lf 3441021) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 7896026197850478526480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564237461) (lf 8855401037858544992332) (lf 14564237461) (lf 14564237461)) (node (lf 141303419347177) (lf 134150351650836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101165137297544) (lf 963877533110681628) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389107757) (lf 7896017197248293535772) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 11141079078) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 101166210285606) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 7969930289725995352120) (lf 11074183301)) (node (lf 57728185999369) (lf 1144021519950659638) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 1080958476085624876) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3490135) (lf 1153051262549065832) (lf 112711552835723)) (node (lf 7717969971) (lf 6641530507245635469328) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418185) (lf 963870381587300406) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 78074720927756) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004465157) (lf 774698305241579536) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 9371846788543219826704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 1130485978969063432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566579) (lf 101165136543766) (lf 8389566579) (lf 8389566579))) (node (node (lf 12819030159) (lf 900812289282998307) (lf 12819030159) (lf 12819030159)) (node (lf 1564855) (lf 1080949679992602652) (lf 1564855) (lf 1564855)) (node (lf 1810589) (lf 14496235547) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131228) (lf 9076770953051996094502) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 1153056756886061112) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 138546787147840) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 7896026214343152943150) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 7969741112153366380552) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582788) (lf 3195235) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 9297915697060171284496) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 8855446061760190873654) (lf 14027432081) (lf 14027432081)) (node (lf 69826438291503) (lf 7231952416195958210572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 1008895936393117712) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622761) (lf 6346436651858344083484) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 9396248588) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 1153012775078117412) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400995) (lf 94568939257900) (lf 1400995) (lf 1400995)) (node (lf 11953832472922519257092) (lf 9371909845535072895004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153045214430691536) (lf 1130534360702631992) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1153061709118554302) (lf 127556503011396) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 127557845188696) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1080959579020197934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 8855337967672552390696) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1130531063778312272) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3440961) (lf 8707800060372300988486) (lf 13490004103)) (node (lf 130303739125925) (lf 1008918473160097827) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 9371954891426951331886) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1153022668803866632) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973577) (lf 3482023) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424645268) (lf 6715425569931664982032) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728659) (lf 1080987063388209216) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 118756785979406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429642887) (lf 819740898585133084) (lf 14429642887) (lf 14429642887)) (node (lf 2056371) (lf 6641611578635998052380) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 140754333892628) (lf 778315) (lf 778315)) (node (lf 7986683961) (lf 7969885242734605287460) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 17181884534) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 900819985864613942) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 7896017206044386557996) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3342663) (lf 1153056758496673872) (lf 1155085)) (node (lf 11142328850567594852366) (lf 1135030262339436640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040730767) (lf 8265060178308352278580) (lf 16040730767) (lf 16040730767)) (node (lf 59930162339885) (lf 8707800026287440527368) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 114358941221000) (lf 3359103) (lf 114358941221000) (lf 114358941221000)) (node (lf 135802505339063) (lf 9371765723749927010320) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443285653) (lf 8855446079352376918102) (lf 16443285653) (lf 16443285653)) (node (lf 9445818464107210014928) (lf 8707908119275567382548) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118759605059720) (lf 1008913529384468508) (lf 118759605059720) (lf 118759605059720)) (node (lf 16980091061) (lf 819740898383806492) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 1130512369261789222) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 118758396592166) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3309863) (lf 1153035866164822072) (lf 1105927)) (node (lf 92919941079177) (lf 112161125400640) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 9298059827641410191404) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798663) (lf 6124994647185017716744) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308936883) (lf 7526974222785304559632) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 1144014369366474806) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 91268860657676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312403) (lf 819744752043212816) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 9298077826646756917264) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415315) (lf 1130511267736879112) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329300533) (lf 127553416003606) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1556622) (lf 918841537642201128) (lf 1556622) (lf 1556622)) (node (lf 2089151) (lf 7896107269240841109532) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 16846274670) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 108863999754296) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 3154485291) (lf 139651063988288) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 9371765740242601426990) (lf 1679563) (lf 1679563)) (node (lf 7584161833) (lf 1153012773199069192) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 93091568007182266614972436) (lf 774698305040252944) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16175079633) (lf 9372026953419035902006) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735787) (lf 9076626823570268815372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 1080943082922860560) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 756690503600504860) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 1130531059214909452) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260759) (lf 114360215797796) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 55528357437477) (lf 963864884029186092) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758963909) (lf 8264916056523206393896) (lf 13758963909) (lf 13758963909)) (node (lf 140752589619408) (lf 1130512371275055172) (lf 140752589619408) (lf 140752589619408)) (node (lf 141304358904033) (lf 17181474884) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 135254426697816) (lf 1597575)) (node (lf 30239724199943) (lf 98966985769012) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 8855355982071061905448) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 140754334384208) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342585993) (lf 3547567) (lf 9076770970644182138950) (lf 11342585993)) (node (lf 1062952877763674276) (lf 1080976068271767619) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 8264961099116549947444) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 7896017190651223769104) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352149) (lf 1144046255204073536) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792662171728) (lf 8707836058382994440206) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14563860629) (lf 107212853215260) (lf 14563860629) (lf 14563860629)) (node (lf 4362575925) (lf 7527055294175667142684) (lf 4362575925) (lf 4362575925)) (node (lf 1007699) (lf 16845553686) (lf 1007699) (lf 1007699)) (node (lf 7047159865) (lf 8781623046772594769956) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 8707746009480191049784) (lf 4630814725)) (node (lf 22542605918217) (lf 963877534855512118) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 819749694476828716) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 140753326931995) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3457357) (lf 1153049062452035672) (lf 42334217805837)) (node (lf 855780147877691534) (lf 1144037459110920259) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040648847) (lf 8265105214304626065460) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091627) (lf 1153040260990173192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 1008885487811166224) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098997070428668052) (lf 9372026971011221946454) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1990771) (lf 7231862349700968775702) (lf 1990771) (lf 1990771))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 1135011022027194524) (lf 8264961085922410414108) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6241755165) (lf 1130534359494672422) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347516) (lf 135251071254566) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 9076770962947600744504) (lf 4764803079)) (node (lf 128104447402121) (lf 117653516083264) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 9298122878036193493036) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 9297861653864642740240) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192721) (lf 9371846809433940754486) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 108861046964236) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10537312403) (lf 79169334018064) (lf 10537312403) (lf 10537312403)) (node (lf 3825655849) (lf 9298122862643030704144) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 1130531058946473992) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 91270471270436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6510092317) (lf 1008898681950724136) (lf 6510092317) (lf 6510092317)) (node (lf 614467) (lf 9371846795140289593372) (lf 614467) (lf 614467)) (node (lf 6510321753) (lf 16846340214) (lf 6510321753) (lf 6510321753)) (node (lf 14093884496544902398014) (lf 129754720993336) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 8707800059272789360708) (lf 13356032135)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1008901980485582894) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 114358336749576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745239183) (lf 3457387) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 8264916043329066860560) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 1080973869248479296) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 9002947933666353479692) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777044238822162438) (lf 1144003925214478352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 9297915703657241051164) (lf 516139) (lf 516139)) (node (lf 1777879) (lf 16845488142) (lf 1777879) (lf 1777879)) (node (lf 140204310323383) (lf 130852890460196) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414891845003001860) (lf 1080958476085649452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 8264952085320225423400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1130533261996294212) (lf 1892581) (lf 1892581)) (node (lf 141304291885280) (lf 129755660517446) (lf 141304291885280) (lf 141304291885280)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 118761215164496) (lf 90117)) (node (lf 125906229469349) (lf 819750800632234030) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 963862685005905960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1130517868967493702) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 1153040265016705092) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 1080973874818842696) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 8265060175009817395246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789159081) (lf 134149546344456) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745222791) (lf 3211631) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 6715398548333900709904) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085524113) (lf 1080976068271767616) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 9076870017950147264524) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237127) (lf 878296495806578716) (lf 1237127) (lf 1237127)) (node (lf 1548467) (lf 774704902110019612) (lf 1548467) (lf 1548467)) (node (lf 1777865) (lf 16845537300) (lf 1777865) (lf 1777865)) (node (lf 1144050110474928310) (lf 8560118002699601379364) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 130857722298476) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 8855446054063609479208) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 1108004263508508699) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3293509) (lf 1153051260267364422) (lf 1006739467)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1008905279020466228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478765) (lf 7969885227341442498568) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697059465) (lf 3375485) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633159703) (lf 819734301314039824) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482329) (lf 9298167929425630068808) (lf 16443482329) (lf 16443482329)) (node (lf 141303419363561) (lf 101165002326036) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14563844233) (lf 918841536836894748) (lf 14563844233) (lf 14563844233)) (node (lf 4094074909) (lf 6715425576528734748700) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1130538756467507222) (lf 1810635) (lf 1810635)) (node (lf 1693417238545760312) (lf 9076843009546522525732) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 8560181064089500958776) (lf 10000375941)) (node (lf 31338833158153) (lf 1080963977066709046) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 918828887084367916) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1130538762775740532) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 3244369) (lf 1153056759033544792) (lf 112709673787531)) (node (lf 1466419) (lf 6198808649475800924176) (lf 1466419) (lf 1466419)) (node (lf 130855441318030) (lf 9298239976024551850036) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823949) (lf 1153052355618258952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 945853788350218387) (lf 878287698908119056) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925158) (lf 8265042144118633463824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 2056219) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 9076536757075279380502) (lf 16577880275) (lf 16577880275))) (node (node (lf 120958896808084) (lf 810740302842593320) (lf 120958896808084) (lf 120958896808084)) (node (lf 4228309039) (lf 918820090991345692) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 16845930564) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719037) (lf 1153022670817132582) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 1153052358839484472) (lf 4764917767)) (node (lf 828755251310133384) (lf 131952334995520) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 7896017207143898185774) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 7527028265980833103888) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 8855401025763917086774) (lf 14027432137) (lf 14027432137)) (node (lf 62129856897071) (lf 134149814779916) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147925125) (lf 918841536031588368) (lf 12147925125) (lf 12147925125)) (node (lf 101717107974313) (lf 9298239956233342550032) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108004270019068054) (lf 140754333794312) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800691) (lf 8707610890496253411364) (lf 8523800691) (lf 8523800691))) (node (node (lf 417827) (lf 1144021519011135528) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 8265105201110486532124) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 1130522266074546232) (lf 141302345474265) (lf 141302345474265)) (node (lf 1153061709118619886) (lf 108864805060676) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 134154378182736) (lf 1106053)) (node (lf 8412526040113757855906) (lf 900827139535339566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 7527172394363048755240) (lf 14430036103) (lf 14430036103)) (node (lf 1990891) (lf 1130538759688732742) (lf 1990891) (lf 1990891))) (node (node (lf 9731907719) (lf 3350935) (lf 1153051260133146692) (lf 9731907719)) (node (lf 11068532865973856059404) (lf 1144024264971190339) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939107644646129676) (lf 9371909855430677545006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1049465172316979368) (lf 8560117987306438590472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 3375473) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 8264925050528321617936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1080981565829988416) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 7969732108252646506510) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282159251) (lf 810737553593761820) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 8855211860285916020764) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130522263658627092) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 7305793448880598712356) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 17181818990) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 100060054945846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 8264925065921484406828) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3227975) (lf 8707908152260916215888) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 1144031961552699459) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027415695) (lf 7527172400960118521908) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930605) (lf 1153030365385375752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936828446616682632) (lf 3473789) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104703966975552176150) (lf 8264961079325340647440) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449493) (lf 8855446073854818779212) (lf 16443449493) (lf 16443449493)) (node (lf 132507057856721) (lf 17181081620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118757323341960) (lf 1008892084880695324) (lf 118757323341960) (lf 118757323341960)) (node (lf 8389107741) (lf 8264952078723155656732) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 16845684774) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 107763280150566) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 8560226100085774745656) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 109955995140131) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107668906183) (lf 1135001672419377196) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 8559919828922833928200) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720901) (lf 3178841) (lf 9076897090125446414440) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 6715317483540607893520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 1008906378532094006) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 1153002877862707212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1243022086335799314) (lf 783715955024183312) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9076653868811560468630) (lf 7896125277042280857616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1130494775062216712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679221) (lf 108861718052886) (lf 7852679221) (lf 7852679221))) (node (node (lf 12751913102) (lf 900812295390167080) (lf 12751913102) (lf 12751913102)) (node (lf 17114325175) (lf 1134992876326354972) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 16846094424) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 8707908129171172032550) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 1044936279962468488) (lf 138551552344128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 8264961095818015064110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3228003) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 6420241635954756255760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 9298167919530025418806) (lf 15101206729) (lf 15101206729)) (node (lf 13503584177088541573222) (lf 7674674273965792755724) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10537312389) (lf 1008885487811190800) (lf 10537312389) (lf 10537312389)) (node (lf 101717040857256) (lf 6420223628153316507676) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332287348809) (lf 16845471756) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 101166076067876) (lf 8523800631) (lf 8523800631))) (node (node (lf 1466531) (lf 94562496806956) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8855446047466539712540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823844560) (lf 1130537659237564472) (lf 123709823844560) (lf 123709823844560)) (node (lf 1148555360443678910) (lf 129755526299716) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 129756868477016) (lf 1597573)) (node (lf 1368103) (lf 1080959575597277230) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 9371846801737359360040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 1130533262801600592) (lf 1990819) (lf 1990819))) (node (node (lf 9731907717) (lf 3473729) (lf 1153035867104346182) (lf 9731907717)) (node (lf 130303739125901) (lf 1008918477656555596) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 9372080992216517935150) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261412394) (lf 7305793433487435923464) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44531361898505) (lf 3539313) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 810727102059282448) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1135030259721961536) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 135249460641806) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429905047) (lf 85766202220572) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 6715398554930970476572) (lf 2056363) (lf 2056363)) (node (lf 1007711) (lf 1130494776001740822) (lf 1007711) (lf 1007711)) (node (lf 7852597337) (lf 8560181053094384680996) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 7305793459875714990136) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 900827140072210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 8264952087519248678956) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 140754334580840) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3408201) (lf 8707908156658962727000) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 1135030259721961539) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040681671) (lf 8855355988668131672116) (lf 16040681671) (lf 16040681671)) (node (lf 68726792233005) (lf 8560262102494514708488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 900799095143661584) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691524) (lf 9298167937122211463254) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1085498367919587536) (lf 1153056754470141972) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118759605043336) (lf 1080949679992627228) (lf 118759605043336) (lf 118759605043336)) (node (lf 12684992669) (lf 7379517370382741323804) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 1130522264866586662) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 127554489745446) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 8560262128882793775160) (lf 1006706695)) (node (lf 128104447402149) (lf 112155286855744) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 7896125292435443646508) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 7305586267904576503816) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479126669) (lf 3440987) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 7895909104260166680592) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 7896107283534492270646) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 8560036924712169029644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147925139) (lf 819734301515366416) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 9371864802941729341456) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 135249997512726) (lf 16980549875) (lf 16980549875))) (node (node (lf 12751913102) (lf 963862690173468712) (lf 12751913102) (lf 12751913102)) (node (lf 1441187619047702584) (lf 8265042150715703230492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 16846323828) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 114361557975096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 1153030369411907652) (lf 13355835527)) (node (lf 3154468875) (lf 918844280247222339) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 900815587818078254) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 101164197019656) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956875) (lf 3178857) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 7379472327789397770256) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206673) (lf 918844280247222336) (lf 15101206673) (lf 15101206673)) (node (lf 16175194347) (lf 1153029266142167052) (lf 16175194347) (lf 16175194347))) (node (node (lf 47832446984211) (lf 1134996725959720976) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 7379454319987958022172) (lf 499739) (lf 499739)) (node (lf 1549291054346977352) (lf 1130537656284774412) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826975260727) (lf 118758262374436) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528894341157) (lf 1008900885470511148) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495621) (lf 8264925063722461151272) (lf 13490495621) (lf 13490495621)) (node (lf 843877) (lf 1130517868833275972) (lf 843877) (lf 843877)) (node (lf 141304224686305) (lf 114362497499206) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 17181638744) (lf 1204363)) (node (lf 56628540203047) (lf 98960543318068) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 9298077839840896450600) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 1130531064315183192) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490069641) (lf 3178821) (lf 1153040265150922822) (lf 13490069641)) (node (lf 1062944631225090188) (lf 1135019264605519939) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 8855256909476329340980) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 65424767508519) (lf 8264952072126085890064) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400389) (lf 1144052852273938496) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792662138960) (lf 8707908115977032499214) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12416376969) (lf 900805692213452828) (lf 12416376969) (lf 12416376969)) (node (lf 4362575917) (lf 7895990175650529263644) (lf 4362575917) (lf 4362575917)) (node (lf 1007691) (lf 1130504671606538262) (lf 1007691) (lf 1007691)) (node (lf 1693418338862825560) (lf 9002983975657512042532) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 9463472261) (lf 3211553) (lf 9002893914660080746552) (lf 9463472261)) (node (lf 57727112241189) (lf 1008906378532012067) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 8264961094718503436332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 140754334613612) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 8781713147352444665944) (lf 81000833945388945089052676)) (node (lf 1071961176664260774) (lf 1144037463741677664) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855844004038) (lf 9298122882434240004148) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507057873101) (lf 8707908112678497615880) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 1080943082922835984) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269451923604) (lf 9372081014206750490710) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986913395) (lf 7969732112650693017622) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946329101) (lf 1144003926019784732) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 8855256896282189807644) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1130537658029604902) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 17181229094) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1543626759) (lf 3375405) (lf 1153040264211398712) (lf 1543626759)) (node (lf 101716168319113) (lf 117660831105088) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 8855446056262632734764) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 7969732104954111623176) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3375457) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579221) (lf 9371648630159615164432) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396644407632368042000) (lf 8265060179407863906358) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298226494919463764140) (lf 114358605185036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 107212047908880) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 9371909838938003128336) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 1130533257969762312) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 6789149506826970382372) (lf 16980549813) (lf 16980549813))) (node (node (lf 6510092305) (lf 1008913530189774888) (lf 6510092305) (lf 6510092305)) (node (lf 680003) (lf 7896125283639350624284) (lf 680003) (lf 680003)) (node (lf 6510321745) (lf 2097403) (lf 6510321745) (lf 6510321745)) (node (lf 14093884496544365527102) (lf 130854232637496) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3424567) (lf 9002947964452679057476) (lf 1122313)) (node (lf 15772000427) (lf 1008916274136809539) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1080959575597252654) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404841) (lf 118756383326216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187983) (lf 3195245) (lf 1187983) (lf 1187983)) (node (lf 103916265447589) (lf 8855211853688846254096) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353741) (lf 1135017065582231616) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735727) (lf 8560262104693537964044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047979033059334) (lf 1143993478645571600) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 516123) (lf 9371702679952213475356) (lf 516123) (lf 516123)) (node (lf 15101272279) (lf 1130512367651176462) (lf 15101272279) (lf 15101272279)) (node (lf 1144050111280365782) (lf 134151425392676) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 7379517376979811090472) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1130534361507938372) (lf 1925349) (lf 1925349)) (node (lf 1157564759124345056) (lf 130855172161606) (lf 1157564759124345056) (lf 1157564759124345056)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 127557308317776) (lf 155653)) (node (lf 99517413499013) (lf 95668450885678) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 1008898681950699560) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 1130522267014070342) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152082650513412) (lf 3391803) (lf 8707908145663846449220) (lf 9740205152082650513412)) (node (lf 11068316684945203691532) (lf 1135017065582231619) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 8855355985369596788782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 135249057988616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171591) (lf 3244399) (lf 1171591) (lf 1171591)) (node (lf 134702322458773) (lf 783705504295010320) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 1135019264605519936) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452463) (lf 1153056753933271052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1499287) (lf 783715955829489692) (lf 1499287) (lf 1499287)) (node (lf 1548459) (lf 7527046286976412385308) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 1130504671472320532) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 8707691955289546227748) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1089541) (lf 3260687) (lf 135255768875116) (lf 1089541)) (node (lf 100617059377319) (lf 1008913530995081268) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 9298167911833444024360) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 1108004263844298840) (lf 7315693605) (lf 7315693605))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 8560262142076933308496) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 1080981569252753494) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1080962874132135988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930661) (lf 8560181037701221892104) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 7379517363785671557136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832836757) (lf 9371954905720602493000) (lf 14832836757) (lf 14832836757)) (node (lf 132507192074449) (lf 114359142055956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14564139157) (lf 963859940924637212) (lf 14564139157) (lf 14564139157)) (node (lf 8389107765) (lf 810733699129049116) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 16845668388) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 9076897052742051069988) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 9002902921859335503928) (lf 11074117765)) (node (lf 57728185999397) (lf 1135007169977540662) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013063) (lf 963864884029161516) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986815079) (lf 140754334679156) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 3359063) (lf 8781713156148537688168) (lf 95118293049483)) (node (lf 3691421747) (lf 6346382602065745772560) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 900819985864589366) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 1153056753664835592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 756694357259911184) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8855337954478412857360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 1130481580922486792) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 1153011674626949142) (lf 16577880243) (lf 16577880243))) (node (node (lf 120958896808076) (lf 819747502097350696) (lf 120958896808076) (lf 120958896808076)) (node (lf 8523341879) (lf 963856087936139292) (lf 8523341879) (lf 8523341879)) (node (lf 1810637) (lf 16845946950) (lf 1810637) (lf 1810637)) (node (lf 141304224653501) (lf 8560262118987189125158) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4765048839) (lf 3522861) (lf 9076897063737167347768) (lf 4765048839)) (node (lf 1044936279962468516) (lf 131948912074816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769540) (lf 8264952088618760306734) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 6789149491433807593480) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582794) (lf 3539297) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 7895963147455695224848) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 9298122883533751631926) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574767) (lf 135249326424076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220741) (lf 963859940119330832) (lf 1220741) (lf 1220741)) (node (lf 12416639157) (lf 9372026932528314974224) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270018969750) (lf 1130484879725854732) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986896951) (lf 9002758795676143108132) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351843) (lf 783720904101576748) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 8855401011470265925660) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 1130531062167699512) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106302) (lf 114362363281476) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 135253889826896) (lf 1138821)) (node (lf 8412490009117514285188) (lf 918829992434565166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 7896107275837910876200) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 140754334302278) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 3375425) (lf 7969930297422576746566) (lf 92918464454791)) (node (lf 11068532865973856010252) (lf 1144024269602144328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 8855446057362144362542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110232232) (lf 8707691939896383438856) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1140973581) (lf 3408241) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 8855220860888101011472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761491) (lf 1135024762163740736) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 9076545759876487626766) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 878300893853155356) (lf 14429642899) (lf 14429642899)) (node (lf 2056383) (lf 9297933718055750565916) (lf 2056383) (lf 2056383)) (node (lf 1007709) (lf 1130531059751780372) (lf 1007709) (lf 1007709)) (node (lf 7986815065) (lf 7969876235535350530084) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 135256305746036) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 107214598045750) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 810742495222071340) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3260743) (lf 9076843033735778336848) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 1080987066810892384) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040730823) (lf 8265042163909842763828) (lf 16040730823) (lf 16040730823)) (node (lf 62129722466349) (lf 7969930263337716285448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114358941237388) (lf 3506557) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730989123407757334) (lf 8855256889685120040976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482309) (lf 9298167931624653324364) (lf 16443482309) (lf 16443482309)) (node (lf 141303419347153) (lf 8560117993903508357140) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118759605059732) (lf 1008895937198424092) (lf 118759605059732) (lf 118759605059732)) (node (lf 12685058221) (lf 8855247889082935050268) (lf 12685058221) (lf 12685058221)) (node (lf 137453719142602) (lf 1130504672680280102) (lf 137453719142602) (lf 137453719142602)) (node (lf 1007723) (lf 108862791794726) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 8707800052675719594040) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 109955995164736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119310502125705) (lf 1144008871808335916) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 78074452492296) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3277145) (lf 1153055660595642472) (lf 95117487743109)) (node (lf 12282405043) (lf 702640711002193936) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1080963973643763766) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 82472767504396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243022085866012676) (lf 810737552788455440) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1515577) (lf 8265060158517142978576) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 16845438984) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 114359276273686) (lf 8389566517) (lf 8389566517))) (node (node (lf 1228942) (lf 900827139132686376) (lf 1228942) (lf 1228942)) (node (lf 1564847) (lf 1144000075715313692) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 16846225512) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 1153056755678101542) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 7969885260326791331908) (lf 13355786375)) (node (lf 1044936279962452104) (lf 139648916504640) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 8855256906177794457646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8707610875103090622472) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3260771) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 6641602564839673528336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 9371954895824997842998) (lf 16174948553) (lf 16174948553)) (node (lf 13503521126143666995246) (lf 8560117989505461846028) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147990677) (lf 1008913528579162128) (lf 12147990677) (lf 12147990677)) (node (lf 516157) (lf 6641584557038233780252) (lf 516157) (lf 516157)) (node (lf 6510288983) (lf 1130504670935449612) (lf 6510288983) (lf 6510288983)) (node (lf 7986798679) (lf 107763145932836) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 107213926957100) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 9298167905236374257692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140752589652184) (lf 1130538758749208632) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304359002353) (lf 134153572876356) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 130856380121176) (lf 1138823)) (node (lf 30239724216359) (lf 1135002771931029550) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 7896125290236420390952) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 1130537660848177232) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11342520453) (lf 3506497) (lf 8560262136579375169606) (lf 11342520453)) (node (lf 130303739076749) (lf 1008918473160097859) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 819754092523339828) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796967) (lf 7379508356586416799760) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564352197) (lf 1144037459110920256) (lf 14564352197) (lf 14564352197)) (node (lf 62129722695761) (lf 17181032462) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659209) (lf 89620667170844) (lf 10134659209) (lf 10134659209)) (node (lf 1126004373065187498) (lf 783712101364776988) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778267) (lf 10066550806) (lf 778267) (lf 778267)) (node (lf 7852597305) (lf 8560262117887677497380) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 7674728341350577111096) (lf 2483200005)) (node (lf 1384489) (lf 918834384642531382) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 8855247897879028072492) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3375437) (lf 9003056061838852423768) (lf 42333143965709)) (node (lf 131403384971407) (lf 1135030264486920288) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 9298077846437966217268) (lf 13624729743) (lf 13624729743)) (node (lf 110016824881924623630630988) (lf 8707836055084459556872) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 918813493921579024) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679371776148) (lf 9371954913417183887446) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1153054011731804368) (lf 6125057705276382412822) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 237595) (lf 1134996726765027356) (lf 237595) (lf 237595)) (node (lf 16980091053) (lf 7527091322972686172188) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 1130531060959739942) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 129753513033766) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3375401) (lf 8707836081472738623544) (lf 1543577607)) (node (lf 101716168335497) (lf 112163272884288) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 8265060173910305767468) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 3473755) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 8264843985735028801552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 8265042165009354391606) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 101164465455116) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220755) (lf 79169132453904) (lf 1220755) (lf 1220755)) (node (lf 35737953558569) (lf 8265105194513416765456) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 1130517864806744072) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 17181098006) (lf 16443662517) (lf 16443662517))) (node (node (lf 4362313745) (lf 963877533915988008) (lf 4362313745) (lf 4362313745)) (node (lf 565315) (lf 8855337961075482624028) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 16509747227) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 118759604551736) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 7969930296323065118788) (lf 11208417415)) (node (lf 7181033515) (lf 918844288233209928) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 918829986595995694) (lf 1925323) (lf 1925323)) (node (lf 7047028777) (lf 107761266884616) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956871) (lf 3211625) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 7527046280379342618640) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 963880277192015936) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735783) (lf 8707754992490189996044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832446984199) (lf 1134986279256612880) (lf 47832446984199) (lf 47832446984199)) (node (lf 1007677) (lf 7527028272577902870556) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 1107962482066153484) (lf 15101272279) (lf 15101272279)) (node (lf 69826975031351) (lf 127554355527716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044227608610) (lf 1008900880973979692) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369609413) (lf 810740296198815784) (lf 15369609413) (lf 15369609413)) (node (lf 876647) (lf 1130522266879852612) (lf 876647) (lf 876647)) (node (lf 1157564759124345056) (lf 118760544075846) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1335435) (lf 3391755) (lf 130857453863016) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 107214463828020) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874311) (lf 9371864816135868874792) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 1130533263338471512) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3195205) (lf 8707908146763358076998) (lf 110512261177481)) (node (lf 1062952877763674252) (lf 1135019269370642508) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 900818886352961588) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 9076680864566774104072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957257) (lf 3539321) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508503) (lf 8855247882485865283600) (lf 65424767508503) (lf 65424767508503)) (node (lf 14161584277) (lf 8855355999663247949896) (lf 14161584277) (lf 14161584277)) (node (lf 1657386792527921232) (lf 1153056754067488782) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14563860617) (lf 900827138327379996) (lf 14563860617) (lf 14563860617)) (node (lf 4362575901) (lf 8264925057125391384604) (lf 4362575901) (lf 4362575901)) (node (lf 614427) (lf 1130517865746268182) (lf 614427) (lf 614427)) (node (lf 1693418338862825528) (lf 9076770951952484466724) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 9076680890955053170744) (lf 10000343173)) (node (lf 31338833174537) (lf 1008906383028650038) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 8855256905078282829868) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 1130537662861443182) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098436) (lf 3539277) (lf 9003074076237361938520) (lf 81000834017453136398098436)) (node (lf 1071952929991475342) (lf 1135039055815114819) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114362766901390) (lf 8855446060660679245876) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507057873069) (lf 9076842994153359736840) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 1134986279256588304) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854576788) (lf 9298240000213807661152) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577896691) (lf 8560027923010472411158) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 1144000075715338268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 9297978754052024352796) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 1130538757541249062) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 8560118003799113007142) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 9003056044246666379320) (lf 2617368583)) (node (lf 128105521160357) (lf 123156241842240) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 9298167914032467279916) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140480991253) (lf 6715371526736136437776) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226405969936) (lf 8855355989767643299894) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007367613317292) (lf 118756651761676) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10537312389) (lf 900799095143686160) (lf 10537312389) (lf 10537312389)) (node (lf 4362543157) (lf 8855446040869469945872) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7305658340891777351716) (lf 16443547829) (lf 16443547829))) (node (node (lf 158336117374992) (lf 1080956280485314600) (lf 158336117374992) (lf 158336117374992)) (node (lf 1614019) (lf 8265060165114212745244) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 1130511270958104632) (lf 6510288977) (lf 6510288977)) (node (lf 115457101795695841518534718) (lf 134152767569976) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40134926016521) (lf 3473719) (lf 8560262135479863541828) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 1008916280780783688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 1135002771931004974) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 127552476479496) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 101716973625493) (lf 9297933711458680799248) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1144024264971190336) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194287) (lf 8707836057283482812428) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237139) (lf 1144021517400522768) (lf 1237139) (lf 1237139)) (node (lf 417835) (lf 6420241642551826022428) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 1130494775867523092) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280365750) (lf 135250937036836) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413531813) (lf 1135001672419401772) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504451858498) (lf 7896026211044618059816) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990885) (lf 1130537660042870852) (lf 1990885) (lf 1990885)) (node (lf 141304291786976) (lf 134153707094086) (lf 141304291786976) (lf 141304291786976)))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 129756331606096) (lf 548869)) (node (lf 125906229502117) (lf 95662008434734) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 1134999473396121640) (lf 14430052551) (lf 14430052551)) (node (lf 1892547) (lf 1130531063107223622) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152083120300038) (lf 3473723) (lf 9076843027138708570180) (lf 9740205152083120300038)) (node (lf 11068532865973856059428) (lf 1135017070347386952) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 8265105211006091182126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110461608) (lf 17180983304) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1433743) (lf 3285391) (lf 1433743) (lf 1433743)) (node (lf 6936804533563976614036) (lf 7527055287578597376016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353681) (lf 1144026463994478656) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 1153003977508569102) (lf 16040911023) (lf 16040911023))) (node (node (lf 1761431) (lf 783712101566103580) (lf 1761431) (lf 1761431)) (node (lf 2056381) (lf 7895981168451274506268) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130511268542185492) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 9002839860469435924516) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 872488965) (lf 3457297) (lf 17181802604) (lf 872488965)) (node (lf 127005338443943) (lf 1080962874132160564) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852101) (lf 9371954888128416448552) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 1130538760896692312) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3162439) (lf 8707836094666878156880) (lf 9597722763)) (node (lf 61026049810471) (lf 1080981565829988419) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898083468) (lf 1135006070465888308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722662957) (lf 8707754990291166740488) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 79724123619464) (lf 3416479) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7527091316375616405520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449541) (lf 8265105227498765598796) (lf 16443449541) (lf 16443449541)) (node (lf 141303419363537) (lf 118757188632596) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14564139145) (lf 963856087936163868) (lf 14564139145) (lf 14564139145)) (node (lf 4094009373) (lf 7527082315773431414812) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 828752499644497956) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1153056755543883812) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 9076689898154307928120) (lf 13221601413)) (node (lf 57727112224777) (lf 1144014369366499382) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 1008900880973955116) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 140754334695542) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 3424599) (lf 9003074085033454960744) (lf 112710479093899)) (node (lf 3691405331) (lf 6420169578360718196752) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 918834384642506806) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 6051171644292049518604) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004465171) (lf 774708755769425936) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 9298059812248247402512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130484879457419272) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 7305658333195195957270) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651824268) (lf 92369916002344) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341871) (lf 1008892084880932892) (lf 8523341871) (lf 8523341871)) (node (lf 2072797) (lf 16846028880) (lf 2072797) (lf 2072797)) (node (lf 141304224522429) (lf 8707836071577133973542) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 1153055657374416952) (lf 9597689991)) (node (lf 1044928033423917192) (lf 138549404860480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 819750793988456494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 7305658325498614562824) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 8264898028930557345808) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 9371909859828724056118) (lf 16174948557) (lf 16174948557)) (node (lf 69826438324271) (lf 17181016076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1482901) (lf 963849490866397200) (lf 1482901) (lf 1482901)) (node (lf 12416639145) (lf 9372080975723843518480) (lf 12416639145) (lf 12416639145)) (node (lf 1108003719927611542) (lf 1130494775330652172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 9076545771971115532324) (lf 8523800679) (lf 8523800679))) (node (node (lf 1368227) (lf 810742501865848876) (lf 1368227) (lf 1368227)) (node (lf 11953940561512800755778) (lf 9298122869240100470812) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345441489) (lf 1130533261190987832) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153061709118619838) (lf 118760409858116) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 17181573200) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1008901984982138926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 8265042157312772997160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 1130522267685158992) (lf 1925283) (lf 1925283))) (node (node (lf 11342520455) (lf 3408193) (lf 8560226107782356140102) (lf 11342520455)) (node (lf 95119232770189) (lf 963882476215304259) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 9298167915131978907694) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992018976014504) (lf 9076626821371245559816) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 44531361898509) (lf 3457393) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 9371729694952907980816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990867) (lf 1144031961552699456) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 114358739402766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 9371720694350722990108) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 1130533258775068692) (lf 761883) (lf 761883)) (node (lf 7986815033) (lf 8560172045895129923620) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 17181868148) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 900819991971561526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 7527082324569524437036) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645))) (node (node (lf 909820592747806859) (lf 3293511) (lf 1153051260938453072) (lf 909820592747806859)) (node (lf 11142328842320922066958) (lf 1080987068958376032) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027382927) (lf 7896125296833490157620) (lf 14027382927) (lf 14027382927)) (node (lf 68726792429613) (lf 8560226073697495678984) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 114358941237384) (lf 3539325) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802102669491) (lf 9297978747454954586128) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832672917) (lf 9371954907919625748556) (lf 14832672917) (lf 14832672917)) (node (lf 141303419314385) (lf 9076770943156391444500) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972878684649324680) (lf 1008892084880957468) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685058205) (lf 9371756723147742019612) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 114360350015526) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 9076734934150581715000) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 109964249595968) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 8265042159511796252716) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1152999579059339272) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 3342681) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 7379400270195359711248) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 1135007169977516086) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 90169349013516) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243022086335799300) (lf 810727102260609040) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 35737953558581) (lf 8855355968876922372112) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 1130504670667014152) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 118757322850326) (lf 7852564533) (lf 7852564533))) (node (node (lf 1556630) (lf 918826688060915747) (lf 1556630) (lf 1556630)) (node (lf 17114325167) (lf 7527172387765978988572) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 16846258284) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 107764488110136) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134610055) (lf 3277107) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 1400875) (lf 139646432993344) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 9297978763947629002798) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584161865) (lf 9076545756577952743432) (lf 7584161865) (lf 7584161865))) (node (node (lf 1215997189231337478) (lf 3309923) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93091568025198314593337364) (lf 6715389541134645952528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 9298239977124063477814) (lf 14027399313) (lf 14027399313)) (node (lf 13503584176538450182190) (lf 8707691942095406694412) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12147925125) (lf 1080953530431176720) (lf 12147925125) (lf 12147925125)) (node (lf 499763) (lf 6715371533333206204444) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 1130512367516958732) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 108862657576996) (lf 7986667575) (lf 7986667575))) (node (node (lf 29140078370853) (lf 918828887084392492) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512599404548) (lf 9371954881531346681884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140752589652176) (lf 140754334187576) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304359002337) (lf 135253084520516) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 134154915053656) (lf 1335431)) (node (lf 56628003282983) (lf 1144021519413788718) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259987013) (lf 8265060171711282511912) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1130538760359821392) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3522881) (lf 8707836089169320017990) (lf 13490004101)) (node (lf 846771849111306380) (lf 1008918479804039244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960662733) (lf 7379517383576880857140) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 7969876220142187741192) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 3375481) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796951) (lf 7527082309176361648144) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443449555) (lf 1135039055815114816) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662171752) (lf 1153022669206519822) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12416376981) (lf 85766403784732) (lf 12416376981) (lf 12416376981)) (node (lf 1548349) (lf 7379481341585722294300) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 10067337238) (lf 680011) (lf 680011)) (node (lf 7852466233) (lf 8707836070477622345764) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 8560172056890246201400) (lf 4630683653)) (node (lf 31338833174565) (lf 963870386754863158) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 9297969755648862617644) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 3391821) (lf 9076843038133824847960) (lf 42334217707533)) (node (lf 131403384938639) (lf 1144037461594194016) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 9371864822732938641460) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 9076770936559321677832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 963849490866372624) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854691476) (lf 9298239994716249522262) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1153054011597586640) (lf 90170020102166) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 221195) (lf 1134992876326379548) (lf 221195) (lf 221195)) (node (lf 16980091037) (lf 7896026204447548293148) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1130533259983028262) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 134151559610406) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 9002983986652628320312) (lf 2617319431)) (node (lf 128105521160359) (lf 117658683621440) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 8265105209906579554348) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3490139) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 8855139796094808195088) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 8855337975369133785142) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 107761535320076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 89619861864464) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 8855401004873196158992) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 1130522262853320712) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 1153051257046138902) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509797393) (lf 1008898686447255592) (lf 6509797393) (lf 6509797393)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 16509788278) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 127555697705016) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 8560226106682844512324) (lf 13355901063)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 963865983540789294) (lf 1663115) (lf 1663115)) (node (lf 108807456308923179341512744) (lf 108860778528776) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956871) (lf 3309929) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 7895981161854204739600) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1008916274136809536) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194343) (lf 1153030365653811212) (lf 16175194343) (lf 16175194343))) (node (node (lf 1252047976952643590) (lf 1135014318145765392) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 516147) (lf 8264898035527627112476) (lf 516147) (lf 516147)) (node (lf 14564384969) (lf 1130538755796418572) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421687) (lf 129753378816036) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931077) (lf 7379508369780556333096) (lf 13758931077) (lf 13758931077)) (node (lf 106994141370981130044981282) (lf 1130531062973005892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291885296) (lf 127556637229126) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 135255500439656) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 900827139937992756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 8265105207707556298792) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 1130534362850115672) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490266249) (lf 3227973) (lf 9076843028238220197958) (lf 13490266249)) (node (lf 8707709974640019669132) (lf 1144026463994478659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 918833285130879028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1153029265873731592) (lf 1941613) (lf 1941613))) (node (node (lf 10035389073414974177288) (lf 3187075) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 9297969740255699828752) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443400341) (lf 9371864833728054919240) (lf 16443400341) (lf 16443400341)) (node (lf 141303419363565) (lf 90169885884436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14564139159) (lf 918823944650850332) (lf 14564139159) (lf 14564139159)) (node (lf 8389140541) (lf 8855220867485170778140) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1130531059885998102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862694456) (lf 1153040262869221412) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 7674737348549831868472) (lf 11074084997)) (node (lf 57728185999399) (lf 1008906378532118582) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125765) (lf 9297978762848117375020) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1130538762373087342) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720907) (lf 3178833) (lf 1153051261475323992) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 1144046255204073539) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130855844003982) (lf 9298167918430513791028) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104127639757) (lf 9003074032256896827400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013723795) (lf 734172510832263184) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1143993478645547024) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 8781388851895389683734) (lf 16443662547) (lf 16443662547))) (node (node (lf 103364630315148) (lf 1144021518205829148) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362592303) (lf 9371765730346996776988) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 140754334040102) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 8707691956389057855526) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764852231) (lf 3440941) (lf 9076843020541638803512) (lf 4764852231)) (node (lf 128104447385737) (lf 123151745310784) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 9371954890327439704108) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 756683906530738192) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078755344) (lf 9298077847537477845046) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999))) (node (node (lf 12147990677) (lf 900827137522073616) (lf 12147990677) (lf 12147990677)) (node (lf 3825639465) (lf 9298167898639304491024) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068102) (lf 1130537656016338952) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135041812513980596) (lf 7969741127546529169444) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 1134999476013858856) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 8855355975473992138780) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1130512370469748792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953199) (lf 135252279214136) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9740061023700435124228) (lf 3506487) (lf 8707836088069808390212) (lf 9740061023700435124228)) (node (lf 1417261) (lf 1080973872671359048) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1144009971319963694) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 129751499767816) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171595) (lf 3309933) (lf 1171595) (lf 1171595)) (node (lf 134702591025317) (lf 9371720687753653223440) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579089) (lf 963882476215304256) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718443) (lf 9076770938758344933388) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159251) (lf 756694358065217564) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558540946620442) (lf 6641602571436743295004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272265) (lf 9932333076) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280234678) (lf 17181212708) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 95119098552453) (lf 1144021519279570988) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664485213765386246) (lf 8264961092519480180776) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876163) (lf 1130538759554515012) (lf 1876163) (lf 1876163)) (node (lf 141304157569248) (lf 135253218738246) (lf 141304157569248) (lf 141304157569248)))))))
set_option maxRecDepth 524288 in
private def p31667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a12928c335046149361ea924c892312442d651bfa37e2272927c02d2469493601683eca49707843298323044145de0f086550441207632e9176814b20740525249862614fc3c05247915e48ec10f5245911622c48e9524387ae19442a08402a4830f440e7523f923e48f64088084a46748cc429523b91b2214291cc60b0e1548de8d088f2a46b0f5431383eca467222c4588400a46315e48b9522f8e7a18ec30a522d8ca2151c201481991b220621a4c66500da103a1a3c34707120d22915c03b024247ba0bbc05b02ed48a6317868aa44f2134912c9151045488e2aa840ea443078409a8319044205e4427921f920e20c290ec4f30bd5486e100831182de0c361888383061944c603c9130a433061c2b1521782c2172429b521589e217ba909c6f90fc544ee1e7913aa423114c3188684a41f483465383a9185948361cf8399073630da905c1e5008a082236ec47109791b662de857f0bd517ee36e85fb0db148263f985eea40f1e9c2db80b7091a1acc902c28b240724ac430c91110c1219644c8864a40309c415851ff8c7e08428fec5c90381147628e85aca3f7029c06f51f98e7a1d7a8fbc73d0c761d7a8fac38103a10cc607f8022865f0cc4197839484670f241e68232a3e717e42fd870aa1db0ac43d490eca3e302dc5ee41f783be00c414181f682db05b418551ef814e038a8f6c7b10f5e1fe23c1c0a703a11dfe3bf86050f0505060a085aca3d7079c8f4c6670465479e2d184baa3cb16f42f551e38b8617aa444c93d06fe226444451e1865224dc43dc91b10f544f61e6913ca3bf1df43bd833f0ac1477619b8560a2fb029c070517ba2f645f28edc1e904f2008a8ddc0592375476618d8220a3af03dc09751d59022200e40188a70801474e32a8400a3a3067c0e7440187ae10028e7d1cf0f2a1e4c82c51cfa0ca1e6486051cd87ae019420150538f161e2482951cb83ce198c30a51c983c20c8c03f8221238f212440851c58f6216b28e1c2550cc601ac11751c18a2216b28dfc921102546f68d088bea3770f5c20080832373229c48f8810a36f374c8dac7871bb146ce3c38e16a36310dc20e8d52a1cb1e9c87251af8c2a1ecc3a185aca35b2b845b981d7181d46ae22b8684a353195c34351a7877e0f4a48cc9290f3e202e4058918a34b0e7c3dc51a38ce208547d943eb87aa0faa1fec3d707f9468648f88a6a33f077c0fb47b98f4e1ee28cec117023a3b6a8cdc5170b5946663d383a50f711cfe3d9873ea32f0f5430e842907d5465623884a0a327146c2d6473f8e7e16b28c8c75b0f9903a61e887e881cb039400680e8a1e70f24879518f8b8a0fc4250518d8eae1d4c30a448d87521acc3de4487890e162c246518b8b6e1aa487247cf8b961f3a8c4c4750f6a1bfc3f4838b0d39461e3d787cd0f9e1cf431a8614a30b079401f863d05fe096c1075183895e15828c0d0e111b545fe2ae916ca2fb40447eb8791203d45ee8bd8fd50f1e40628bdc7990f1a3f7a8bcc3cf0fd545de0f3833304ae08c28bac61f03ed211e1ef8846a2e714342b151718aa6103a8b7c51b0a5a16b28b6c33f22ad45ae3178686a2d31cf48b3c3370f01459629085aca2c7171425150ad87be111c32d840ea15342a4824904b0f1a413a854d0a9214a1e4485650a98f321e3c854516187620ed410847eb8f621faa8afc3dd03ca0134011515d8a1a16b28adc5c50b5920ae490882a9203247c480455b8952156c2d651598c7e01341fc48a391b2228a41fc921107d455e39e8780908f1554222840e9013202442348cd920e23328aac4af095a0afa8a9c7b10466198c33387eaa2a3199c118514f83ce08ca8a6c5c321b5452e08382bea2930ecc86b514782d645160ac8022a28705540b28022a283041c13b82bea1af172486b513f8b8a14d289ec10703a144ee3d887090fd144e60f38669046544de3f68d12905b241c41648fd922a23f2802c72d0e52401289ac7af0f9d44ce490889ca26319a411848c59266231242ec92710b9232647188c8a25f202c463512d9192238c43f40dd8b9a0372894c5cf22511f963d887e4a257227449088f4a2530edc0e251278e9a0e943dd51258d2a1b52487c90f0e3124c643a891b125121c6498893310e1448e13b82baa2431964342511f8c5e1d7c30286848d1f17e43be468d8d1a17e4347511d8e36243e498893312152036406890ea2130e9c884511ba1c2248a889c3a3222544660f481eb0729445e13b829ca22b1ebc1da86d10fa143de3d390f6a2271e9c2dd874d0f7543e61de90f8906b249c41a5111a2020f4a887c1fd075a0a5a628c39f073631420a0c141039d21ce4938872a21b0f841f185aca1c7438c38e510b8d560a2a884c5bb0d561ef2883c39f073a2f5a882c277075a0e52881c7a706ba1d341e987b92203249444750ff875e057c0e150fd9daa045c73950fb85620df419450f9858a0ca287bc5bb0f7543d60b381b2a1e706140e750f1907a212648f8848a1df24f444bc3d3101f203c44b48e79006239c2fb50ed8fb643ae49c886d922221b2874c2b11216219e4998866827304e401150e78a1a14da872c7190f7a438e4868925924e2492870c9331261437e1d68298a1bb24c4499888c81bb037486dc3b3038943661db85cf21af05840e150d58c16180c0e7818721a706143c050d1813e06ca867c4750975) (ReplayFast.packedGroup 6 0x454c7854ec79d8e3c2e8ba8041007a067495192a70a693b1e03492b9232215747b89175008200ec958819d01263c2c9038ec7256d4ac603492c1256215748c88f0b833606747c08f0b1f2944ae89592baa5634ac47c984291f154b0621984271f1d4afe95d861d006e23d495ed13307d94aee30e8676a57319842075175a2ea066c7b552b78bba2d0a95ad23b22ed4ace23e9196a56310742098f8ea55b18dc1fc52a78b4e12f2930c4770045491e9308f72a45f02fc01152278b860702763c11502363b1a8e4c0ed244e087a8bac0691ee245d4050819d021248bc0f391512322130489b8663046205fc92391c91ee617746908f6f24c315047be524787ba008c23b84bca45f3dc49179137248e3dcc2ee8c0f245a49847ac527f8e461a32930cf6f23a622ac46184e10e1a1a32916d22d1ee9491e7b9841b1edd48be7b8840f0aba454c3308f751e1617742199207181e48b611f8f58a40f4aa42f551df8cc608ba8e4d1c91f22104c7c651c9884e106c7c54f0b9ebe08fc78551ab8f1e3df28c5c5bd0bdd449e1e881d0801320b40044f0b9e163e547af8f9d00ba449c8ec517580d2067404c8f731ee245d41a685dd231646ac132518b9ee217748ba918aa24f192402e8851115e449c7c8841d080146ae8c89137168610cc20d8f92a32319a4207518ba2a644dc5aa856f168545d608a8f08a2a7196c2075137a54617aa893c55d0f1e3e72885c66723bd442602a91c89063110c41850f98f4e462a829c64d248d24ce1d49206924f079c8a9491f8752442a48dc3dd255924561ee922e92230194930490787ae48b247cc06524fd23c63c3905291df077c8ba448d8f4e1232476c7af232123ae31891aa91c71fc489b47bf8f4e1efa0fac1df03e907ee0ef81fa83f3077c0fc41bd836a06f21f3c3d507cd0fa61ea83e887df0f541f748e1869e43e2111c1e10445100e1eb8402843f078410f421d83c208723ebc7a90fad1f763d487dc8fb31ea43ec47d58f521f5246cc7a72211235e3d391268f771e9c3dd440587ae10123dec7a70f791f6e3d487da913310b495348819132220241cc899107120a644c882890df238c43748bb91c62382445c8e31175206e445881a900f236440348af91b222ba349c9110d2522e648888b890b3244442c48279222209a43ac91b10e9215e48d8856900b249c40240a5924e029245bc927116d2216499888490ef24cc43b42cb920e0b2a461c9151185200648f88008d2723e434945f791e217da46ac8ef0bed234647685f6910f23ac2fb459f91aa167a442c8d10b3d21be46b859e86ff221c1bf4805910a0dfa165c86f059500264028008900320040044807900e0022957c57523c945de0329176867b108c19e423383ce08ca8ffc1e523fd470e0f391c283ef18940fb52138f62484a8e9c06523a51f3e3d787cea2c307948b0484780ee211a13ec1e904f91f8e3d887e28fcf1ec43f347e98f621fa2117c1e7045d08b60f3822c84230794108420f83ca083a105c1e5041508360f2820c8457079c115469d8f6a1a723e6c7af0f991f2e3d787ca8f931ebc3e4440f87be103a16ac1eb05a908260f282088fa31ebc3e850f7875643da1fcc3dd07f1454603a91508abb19942ae481d80ea2072074c7b101d144e603c9138a2b30f748ac51158b964452956c49507f14aae286855e854305f4011429b85360e1415052a98b4612fa418c04107be18ec1fc852d0a364a2a412c831120e2092953c03711a50d2622683df0aa60d22952c6950da54a8e2d184bc893b18dc24e525180d6095492848539116214a92fc23f24bd4a8623884a2a537197c94d52338c8e48ca8a8c1e7067e454291bd2370ced49460f39250a52b0f5c94a529f8cce0cd48ab527183c20aa410f43ed87aa0fb2110c1e10441497e0f0864924e1491e0f0925f0552491a94ec64723a94a6e3ef877aa3d301d40f3833f23d14a663238400a52f00a404241018202008a94ac543080544c60f383352261234e1ea861d07d9231e2a4859f118e246c46940ab815616b2949c06f03a149463339250a5231a5c2d6528f8f821b4a946c70922f146fe8df8084a44701dc911452f8a3216b228ec52f0a3915761ef80770aba103a910c061244124862e285369047245441180ee91f7248447d528b88e216b2482c91512091bb6376885311162422441c93311060dfa253c5c5094d4a262888142a4a7196c9295287826a00dc0a652858e7a1dea941c5f308010ffe1eb83fea5030a8c077527f863245da922c065248a45da29ec1e7226114e629c85a10a7949ae032926aa48b4914429527d8c5e1c8c8d4527b8792074293cc62f24af1964343489d913a24840329256a4ef1df40c4877aa4eb197412c925988b64962939c4b50b5949c618c8220a4df169c2af449d87ba011c24e526d85461bb2935d24324764762934c471097d47660f091d8a4cf1a4435b52658fa61df2931c53f0efd05e609a8178a447196c1ef844b244549861eb8323245a45dc91dd23b115d127624e83f88923126c24852538c62494a91fc5590b59229e91f88a6a2e30f7c32c844b22e1497e3268400a4bb170490e433d80b2490a19cc339067a0e52474c92111d217da118c1e70461496e32d844124b318c434552579152474a92ac1e100ae476632991d881131a5436b4087810e000404452538882)) (q (ReplayFast.packedGroup 6 0x4d2e3e08298a69307f418453478a1a15829a2c0d122514d0e10a8326a6830b143b58215064e21ec49b930ea67f13cc2f7533d8ad21e7a99dc5810bd54ce62bd85eaa66f059c18553358b7a4cce2c0921ca6631b949914f478bfa3d1a997c4d121f14cb6279918aa65712c480753298d9244d2993c92d1176177a992c6cb01aa0a72991c90f0fb54c8645b8488a6271ea43ba82c526254c2e1e6930a926324c4177531f926a249446b531d861e0e3c14c531b91921f7298cc79f262f202c49b531590de24ea989c8890fb94c463ba87d8a61f0f143b587d8a61b0b14441530b81f20742984c5750bd94c1e07c82be9193232449d5305911624b2981c63d04154c0606881c4a5ff14dc29992fd80964ab2941c6350ebe3d1e30586d29ccf18cc1054e538b860712728cf471ca601940318e509ca73d1c73380611ca53d1e02a805700b23d1a91ac44f250504e60378138856f01c415b437f856221b41bf51bfa37e48d297dc63f08a2246a412c07110494be6441885b0515126e023849b07f14bde022820ca25b44b42a552f58e4a4842785c62b1e154bce005820e8e831d0416a52f180ea0ccc11852ef809218f4182820ea5d700b404252e98a9e16b2421c84303f14b9e1548ec6a5cb10f448d52378c8648da96ec63108a6246e023891aa44b18c491252d791862052966c2fd041d4af617292bca58f18bc34252bd8c5207e2958c64d004e04648dd5295859a0d128ead1d501094a0631884570d1549ae18c8bfaa48f0474041421f8c9e015c08982a90106471c10f524588ba1a32912c44107f1477e334822ea387193402c8027023210048dc8080a37b00dc17181f8a35714fc202516d80c20c6411051378c7a083a895c16721cd06060c08142913b189c01b889ca0a700e431592bc9f4b4b8441e4fa38cae4b1a421c843105a05327cfc63f041d3e6e07581cc9f3322243eb4f91808211540504f8b8c7e08327c0c03f04113d9641f81f89e8701b422780a09e7f05c40e6489d913a0fb279ec04108b6028279dc15f075e3ce62e681c29e1700e41f64ec78c92090410f48d39026204441f884903f2467c10f822107420b7413883c3100a230643c8328917f015c120929691571b2c39942b7856e198c8a74825856e477a0c5c18b004514be89592b28a4b1494297482380c64a523b6c66722d9000e0018f0881530a4c34c80a888b300cc23e845889b721841bf445989ba230445f913323423c2a0bdc2cd060d03be333822e81db169c25f400389b605ec9288f4300be3dc476384110006118c40e80ed115610041ff876d259a150c7ce40ed80d6095432e822f0546045441140039ee2136c0bd925104aa3d0c02f806b1d8e104441284591eca198c8e1823105460ccc001840107fe191c3b68fa28007045402f88a9115644cc91280ef01da3cf479c800311a520967b98f71022a136c0bd92511e860fec76385dd1e763e8c2a0809b1f3505ee7b88f4309b601ac76392e91f02118c32e822f04620a8c1898f8b0ec245447b286df1ee604547b5805f0f2e3cfc2a180ef104a05ea7c5cec709b64ba47c084630cba3e2c7b98f6b0f2e1e447d28fa70c5e1c8c3434f819f023dd27c5cf651e853e0676384db00d63d0c9748f7108223da402f8647080222ac91281150cce4a041174f69a3563daa7b3d13d23d13d961fd84c09ebb180c36940a9815209f2077c05b01dd3d0e7638f431ede11347b94f439d8e136c7b7844f1eea3cee3cc878d1ed649447be4f358f323daa26dc4db1e112b963c98f7a89b73b1c04d8f71022a136c5728463089e3d7c7ae85dd1f36150c2a08f351ece066c7ad87971ed23d92572c4db1ee20454763809b25d210447b08ae507f6017c32384011156230c96b8f9903992b9626d8ec71eba11347a18f9089b73d0c7b881151d8e026c974841115ca118c227845b1ede474c7b688ab1186136c2ee8f7289b73dc426d8f9b09c211ec386924725d63dda572c4111ee248b457283fb248a3cdc9358f9895cb48b402e8f71022a026c2088ae51f163e6479d844d1edd3cee7c08f3a95cb2b942b692e49f3744dc5aa4f438336073279fcf3f1e853e467b091bd1ebd3e3623d91969f033e549588f8106324b727c5cf8d089a3e2a7c6cf9108863e327ccc411033a066c7ca8f5f25623e043ca864900ba1e3c7cd8f9f1f3a4b647cc905305521c4c7c8821f088621249738f8ca5cb15a48f28ae6a5af15a47b892ef25ae4b92977c5dd1ee146f63cc8f5a89b7474c8de84daa5d7196431686869e8b0f2c1ca4f418b821f2279fcf3f1e8a4b647a052e5a26e2b9a92fc06124bd3da69758f68a4d73dbc7b5926b0f2e4b947be52ed8b7a14d27c5c4591f154bae96c84c0a5d3027c76352e791e64aea972c05d1ede3dec7bf905325c74b647bc523788021c4c91b52e1a342474a96fc7430f014b763c78f9d0c9208843ca88491f363e7c479873d25764a6c3898f98a5b7056c0a152b380664aca96cc73d253549169228f6aa5af19c427052d59ee615147be52d380824b4631883f8a59f196434552cd9e7615047a152cb8792072a922c31924894b261678142a58f1c8c34252858cb24a12916d22d1ed54b162e681c0a58748a429d52c18b8a4ade29a85a709414ac67c08f95047e3d7a941c06d22a545d623980ae9d8f3b1c0e64f0ba5060faa763c0691d8e) (ReplayFast.packedGroup 6 0x1e02a42d485061d210647e8840a9430e5488c827b0c29506e1f0941aa93f01d4493549d8e861852035c06b0455526e1be82aca93305c4194427d87e2127a056c0ad04f90bce1798394a92f0f443f554958eee1852a3bc5c928ed524e2878532a9031acca4053cd8b064f32a48c0eb03a1523e1e48394a91b21849ee537182e24dc2a45c3ad03fa516418750e38d52134487193a78d524e9aa44c1670a71521e101826ca90b0e3c14f54838d56409aa40c0b7051551fe37986f70c2951f61d781c2a8a3027c0fe826ca88709dc14c5331878e4cc222cc41308b1472602e91c8a8431924a10540b80ae502a91bc41d246d14be214852ea6eb0f1c9ba54298c52510a9f6c05928514d2628693eca5cf00a4a02416d875e05b28e1c3ad269122fe21c88be8f5b107c8e1469380ae4b9a0dbc7ad0d2502960db80a48597078c1655311878a4c429b2c06d28a1493e217924e8f7f0ea43df530187664c028e7c5c126c9440e2ab876c920f018c4835057873e440a17cd1cf0f0e1e3c3c69056852b18e414a413b85f204ea7c5c04d1f154f862e793e0a5a7116c969519180f246428ffc04d23fd51ee8ac849d052d51e60e293fb01c551de0e181c5014e451aa3ac16b038d51ce1d881670eb60c2a988c5d5262151c623884e5097d51be1e6810703a551b625d85ad28d719942ac840ea28b0ecc8a252cb81a24ea20c9c193259551a62df84e50bd10c8687087db0fae16541908882a8cf0e2c1c08298a8cb12fc2d185e8805f0ebc86b4009814600bc004546381f60742a30c3c12661517e1e887e6a8bb06141e48340a8b71be40745459871e0e0c0fe8298a8af1b2c14e5455978202d467954538fe213c42f447418b9a07122cfc6d10f9d0dd627392a0865b0f440e94295808a0a54108432b865a0ddc19542338466073a1b9c37506e6167a09dc13b0e813b1e02b8ec6a8a31124a13544fa46a113c969944d8b8a512e238915ca893154c3bf54478f8251162f387f4a8870ba40fc544189c61b72a1fc0a1034e0992a1ec345227150ee01c862b233d503e229940ea37b18ac8de54398c3a0faaa1bc43d286b124c8ac542f808a50baa19c62d283150c60248538a85f18e414a820c908718a41748842a213194c884542d95da02e458b542ba1e2467aa14c4190801509e092803b014150963a6814ca84701d4199822aa3930aa432791c8a84318641208676a83f16ec1d587bca3bf01e48ef541d90c2224a958c41f25610026004814ca81b18dc02084552819506e1ef84baa8331ca434351bb8c9a46eaa0bc62d0dae180c3425415809214eaa09c059080550460938944a81f18dca0644518c6e1144a06c49307f1502e11e8084a81318b4395845d0d09501e31e853aa80b015403f5403808200f429a52f58cae4bd20bcc05502f123fe2a98344914723fc1f7c8a307dd200e2088802a803110c220826691db09c43d4828b25f2216c87088670fba0c8415646c38b8e0ec447646bb8d761b0c30a53ff8c6e18d429953fd90f622429fdd12900864f029fcc18d0322008a9fbc3c90326073a9fac5d10ba6343a9f9c18703994fc60c381cea7df0f240c781caa3270edc2e787af0d8e139c23887d1051b464c24f4289851a0dc414453ed8af24f329f5c4e724d14fa61e887fca7cf26540eb895681131c8404453e58db61cca437c7a710dd4f8e8e38220a7c30edc3e653898b9e4e229efc88f07a54f062e793c0a7bb0e6c9c553db9cbe3e841208f62a7b3034c9eb53c5813204c2160c5cf27890af6160838b05794f5e0b091fca7530ebc9d453d580e6103a246c5b1264e12329e9c6c7093d4f4627887f6a79f1fc49e5c6fb279521be43787bc992f0d741ab8c96a79b058429a53cb879e1fa29e4c5070fed4f1e2e190fea78b057c9e053c38b821fbc2f753c1876e070a9c1c5c127054cce2e19332a77f02c40a29226a77b034c0e0533b89f64cea9ddc66704594ee605881bea76f16cc46b53b584e224ca9d9c51302854ec627285eaa75f16042f653ad80e208aa9d5c2710d5a02e4145533f8b824cfa9d4c15f037d4c8e2669322a47318e410646058c0a48e29d3c5b70f794e9613892f891131ea43b582c511121f629d1c52b0bd94e8648c90f6a73f1e7c98b87d8a73b170c99f539b80ea08aa9ccc86d272f085415553959d22044478b52158b8648529c9c5bd24294e462de9308a71f1b943eb538d858a0d4c176538b84e20a2a3dfc6b30b6e1efa9c4c3b722694e1e2db848ca70b11c424f487587364e1444783d306f20ddc14582ef10ea217a9c2c85d10e60a2c1be82eea7071fcc90a53718ede0ca2403c47726e11b1640388d48d7b1b1435e8614a6ab17549aa53818e8e43da9bfc3c10fb14df627885f0a643245c3d040fd81fa0ae2486d3230e321644990890ca6f71b9487c53798ba64c3a9abc3b526ad4dce0669372a6ef0d6c1e953758dca1f6a9b9c0c100454dc607980ae90df21bc496536f90ee4db63b788e0a6d744443dd536987a644043de5305a60a120a8a2c5c322894d9e2de921ca6cb1fbc2f65145a29a070c02180c522894d8e162934f874a4d3a9abc5c126ad4d8611691390e0613029afc66304594d7627885eaa6a70ecc9a9535ba1c21f6a9acc2391f654d5e3f99328a6ab1da43ec53538b864c029a8c92311ad4d3e177887512521eea9a6c6710e39))) (q (q (ReplayFast.packedGroup 6 0x1a6e61d834f188d0ad615a869a90670f0c37285d526250b664198837110621841be82d9050957161e2877523c24c42ae1c6e520c50ace0f682ec855f0acc1bc82aeab83444cadfd11b26a95336319829aa46313e4a664189831248c2ab4d46f22a255a27cfc04d1f3d56f6317875eab7756ec64c835b199556ee1a88355194556e62dd934ea6f713449bd55b7853a0a6489bc045226d56d62248560ab6701140218306ab6334d4ab08cec9a6b1dac3b78d34ab5f311c0598bc6ab5b0e6c14546978d2e130aad5c77f20d156a600f801301bd53fe10094feab4f523c01f8306ab4b1acc695528d820e51bc2388709251a553e25f954f09c61572140c2810f71568e2fd94831a5555a608395688c17182c3018780a27f0fc489f55a18ff63f82440c8811239567e3338780ab3b07a40f382baab370ea4355891f24061ee2acbcfd91ed60a0c76a548f860e523c10647078eea1f72380c7010e0e18520c7d59723f5062e0c7818aab330afc03a82b8a94b1ecca52559780860114186557597721dac5f742bfaaea0afaacac663046155462e2915c86eb172c3638374a3e347c45c480b518a93b26aa88ec90216044c76d550d8b9e4e24a86869501d147c605991f0a8db525c3d8946cab2723242a45517a21a545a549ca93152e008aac8d12f0a95563e27386dcab1b44342e68a96aaf3446ca9c52f7a91e4bdc183548f860e18f41854169875e05a41868045037d4be637292f923e640aa379c47109ce12fc3799578a5f31aac3729027224a40aa445c2cd291d167614592f910c61674244c88b0911562e2e386c70fa156262dc80b5121953a63d7944c8d8b0f1c43394e88433086c10c86c4ab0f056c19841038786438443b8103110556161388284ab0754aca268c56ab034a8424f804723f555fe37c847109ce525c2ae84baaafb0f1cabdc6e50561520623894b08f7f0ea43df9203290154f6a9e82849cd70f0c1e38cec848b09147d9422f830a0b34aaf822f0689399605683949cab399472a82451cd555e627384bf0dee185435d863b093d55de2d485a50a69552632b9548a93352640e7490d89a20f1c372890c8603173c9e083010fa155be0c181cca6b355bc7ba93591cf955beab78241048e3d629afd35f1f7554f60f6953caaeb1c1c11882b885ef0e3c17b8298aa1b1ebca2f80e90cbe5432ab9c3c3271d55c67438fbb04723dfaab7ce570476398a80ec7e90fce1bfca4a4fdb845a4d7c035865d1d023f6c124901caadb2fac3728b9caad7031405755698dfa0af2ab3c76b2061559619881cca9731af4a5c8614aac74544a4b55618ed23382aafc2cd068155762688488aab708547315293a526073aaacc3ad02d2035c0df55579246438498855558662072a764ce4d1d92046478755539a9a37041248dccaaa33934724810f1cf1553e23884c2aa9b19ec30a554ba3521a1caa4c6590fd50a9618a82a4aa8f08541ac8fa8aa8b101c25d5543871e0a5a117c66700e208baaa0c935262154fe34391a90cb21f92a9ec145060d54ee32c877caa730f1c9aa5525a1ee1e5438d4f998dca1aa426890f90e320dc448581d110ce5492152c3c306360a947cc5537859a54d60c2953528b9498619881d3097e060c9305511839e54440e85535868a199c1178071039554ce32f86050ef954c643d832aaa5f19b438d552d9d0e01ac7dd552b8baa4dd28a5c277229544161e69104a2970f348a554ab879a1bec38294aaaa534d7c89c93ad0981549e43b886703a2073c0758171064b0aac1be8324a9930f44a64414f829e33aa87dc0e928be073c0e886df0ec205c407590faaa4b03ac1585523873e1eeaa90c6f90fd5547e2ca87d8aa3b1dac61d514b8dfa452aa8dc39d07362e22a8cc389059e545e19881d0aa2b171c3e8538f8ed64e3a081c1030fad544e3568d2caa2305f419849099012242234dc69b0159543e1b282cd28e5543688691868e0b0f3c38282bb0cce525aa7cc5c7076253e2a85c761251954261619472aa0f1d6c88a55058df21fa2a81c0eb055554063f6913aa9ff058c18354fd8d8e1f3aa7dc3b10d8e172ca7cc75b0fa1053e6128215191d052e033806f035500160a78005029553ce37e94f2a9ef16842d384a4a9eb059c16794e2a9e7041c9f554f1830e51baa77c481206945063849140a9db1b2c8be54eb8f6a09ec1ca54e986420ab2150c1830541539e03380a0a9cb1aac1388286a9230f44a4854e382fa4a22198c1050661538643b8867042a0d54a6b54df836606b403480a0a42f15e42869216a9bb01f433a824ca2c7139c23880b122c551b69f58471020a51b2153c5bb0f79040e1be82a7064d04060818100862308141885361a75a4d82a6dc881125d53660b38306a9a30d84a6854d7a68653561be82aaa9a70d5c5dc48ab89f222aaa28c68328a153461ab8bfea99f171413e54cd87e2129aa65c16706195326493807103a1531e1e587eaa98b08541aa8fa8a987054c01154c193e627dc30a54bf955a2abc30a54bd8d563152a5dc5b70b762f728a0c3cf228152e623a869ca96f0b3c01154b594820d544ed54b3a85e0c3aa4ac779292952c62e2849ea9570aeca5582bea95f19943c054ad808e11baa54c1c329520712a53c3bf294d52ae0388230a953010c07151ef838a070c02191eea94f0ef463554a585a20e52a51c5fd0bf2) (ReplayFast.packedGroup 6 0x3b0e1328263013e1a12748cbab03aa328a738c2e505c63ca2735ced11c92090476f413f827e0b52730cd2d0276517c07490f307a24fc462e87cf0cbe1aac86a8781204e17f436a4e4f980a07545bb4d2d97da07546894c5d988e07545c4490f86d2080404a82628f9f34440ea8bea85ab1d1416a414f858a0e8c0da827107860ac41bf886910d6163441a885d10f606f414282e3065104ee09d90d9029d04ee09d829397de075468a414f827634540ea8bef229204ec68a81d517de44f46a08d3f18be1aac68a8c911cd6409c2fd8f3b20ae330209dc14f21b244f409d81d521e654ca09dc7cf029e31749c491290526031434f93c127c234442cf8d0109a20ed452e8a610f5e34b4665813b072a0f344874d2da7f60f240c581ce98bb44f40a78d110f9e0ed42cf8d01178e31e4ac4869f2bcd23b689e8c788f9f053c86c913d0f9d20de0f78c048f9f311c5e383a7036a56bc688814f18f239ac8798ccb106e1f3c1c093f11a120ec44198ca2906f09c437288ed2716175442d8d0910ce4fcc075957a8f9f1a7c35687cf1a011a9610a835929364d0a157c22b00d601d40d4414f829e0d341578d3d1a2607545f69149078231741cd83d3111a44f464790f30dca57fa157d13d029e0abc1a686a503aa0f041cf83d3111a438441b9149073e0d341e083d3111e24949d3888d21e634b472795a318a9393e87981c11e7608249068f7f185631940f78bf29a5b0d341e0839f07a622348708369241a581cb028c2a906f55b43eb90f32ae91a960a782af18f239ac37292f9106e037468085b71f320f243524837829e0abc63c86e5178e16ec87986a598f2332c3528c05205608549af46a5869a0da465184dbabca4d42157cd1103aa2fac1cf83c1069a0f4c44690e121e633a4aea82a7a7e207d61c090d6829f44f40fa8d1303aa2fb4ac18c8f0dca0a9c68990f319d60abc612814f1fb60d547e142afa1e607545f680dd1a5a13441d98ab1156a0abcae786a5197d0abe084906320a21424258809f27290a9e64786e51a26568481595d921e6409c6759513069e3cec65f41f5a27a136cac190f303ea0754153839f2b420abc06e934106aa4dea157cbb906aa2dda153d58303ea0e7c0ea84db054e452415746a582be55640fe9519060d0abe5ee956d265d0a9e0fa81d521e6136c06e8bb92b060a9c26b811d17a6027c1ab8e90854f560c0fa81d509b603748798bb9173a0a9c1d681fd06ae3c5a153cbb9173a0e7c41b8bab058a0d3cae191a727e622345f187752a3d07d6ac18c790dca07d468085b70d524cbc4869589074a02c45e393a9194507d68798c792b061b940fa8ccb18f2301410a8fdb1f7507d626d80dd178e560c63c90f3199620dc0fa85bb07561b9415390e51246135c08a811d21c2219c67b87d7055e027c18d8e9083eb08d4ac18c790dca43cc66584db04fe1a94b0182d7075a07f4a5e84d7022a047467b809f1d86393c73084b9056e07d47558fa51ce152f678b86e52ae624d449c8925101a549278bd4bd03a2073478b838902220c1c0ca8e90ac07560c879960309ae047467b809f2b8e3a42b01cccb19460b1463c95c327e6073468481712b8e5712ae1d5c7297b570c2589050838317340ae81c089b744f426d469ba1de4c4226dd58325f207541cf95a121e6136c34d90270bf6576479d902b0dca580a34dc6ab297a1a6c79d8c3289b72e245dc84db1739560e68881d517d643cc8a49582ac1744048d35583a27a316c69e8d11191a5684138958312663cec695537b97e64dec60b534198d64dec66d483384e220ca26dc6e50f521aac13886c510b6242c9c5811b0e310d461a883c726810b660da82d909b606f2a3ac5c90766035ca3a4707878a1c1aafcc6ab2bf158261548fbaac0f31949c78c98ac0b1aac82b47178c92193c38b5513a97a544c62e41c181b20702b01cc65069e31aab00c39f265d573e1cc834f19d64cbc66d5583ab9e32f2906c6e5205643846ed920d2bb2409caff9583297957fe3d48ceb18ba09c436255838d56560aa8fd0e10f52547c08155fd873e1ef2af2c3a50b2b4384af28595261d55be198956f004546be33291aeabf709c41d08804abf31d343dc490f9a2231e4372890f2ae50b7e42e880505be0a1aaecd1250d2a576297ccc471a26344468a92f918f15696a5e8d2d18ba1ab469e54bdab4a1aa4a5e55a5ab4a316a2cfc3b50b3d43462c190d0abef0ed41ca4225844a0d9ca2e55f5833a073aaf9c4b1224d553633f954cabe31be4a4b55ef8c721b4aaf6c4b1292d57ae03d81aaa61b0f0c98655e98c2a525438187eaab8f57a4ae38ca2abd30d741a98cca85db0b1417655618ed6558200dc01b001e0382af3c5c722691c1e2ea8706abcb0b148cf55e38f5e171c286857924e61582136c1ff012a09b2af0c1e503ce0992aefc4b1039554ceaba8bef2ada54caaeec1ff01b60a6aaedc03b01c157662fc870aa33f1ea43b58102901320248cf5533a05654cc81855d78d3e1c62aeacd3f262234c2ae9c3bd078233b2ae8c03b035d573e1a78ce8ab9b1d2c3a785f6ab97196c30a55c98d060fc42c1846e85671d1c15955818b961b1c23895809b031fb4a2d4d7f9afe360440255c786ae3262989d0e126e9136e17182db09b60a1216cc3a105b139ae1df83c71a2920de7358c6b078a324216ec2dd0509)) (q (ReplayFast.packedGroup 6 0x72488c42018b96127a0c7c2fd0eed056e0ad912683030da40b390d082b703ec0ad416f8a2206020adc15b005e08040b786f909ce11c425d80730b8a1ec4a4b946d060615648b8918f11560d8c0c7416f8402056c0b7872f0df2525c0838105059e0da413582338cce47a4119416f840205bc167c3d12be905be37c802f02b60804937941b292e041c07f83690af253d496f8331121e486c0b794c92322199c3ae90cf059d4b7e0f292de82df0da40b78527243549be2c18200a4c3456418642018df2056c1b4816721ea06b404a83d1292e4fc48799489262505be0b78201009d466ead980e69f8b15c467a415ba3e2056a7b0c0cf0045396e23894b124b612ea3bbd1591cb50b3e3d882cd07961fac3bb949529423d820c0c2cf03013ca602083f89cb70bfc29d42fb85fa52ba0fdc6310a65056e1e881d10df2525c0ad95690e5e13b41e8802f0f6212ac0fd85250606396c17d8fc49cb7041407781cf033e148ea928ac28607148c8cd41fb8df2056c082872f0e5a13b401787d30e1a0b5c18182fb284e3ca40fd430389da139c1814b73a6b22b0a181c6f9292e55a408280ef02ce43d4a578e69158615c472d415b87a2074437c941b07a21ec4930830329ce01045b984bb2bea056a5b9d261298d0c0e37c802f24c2530c082810724de525c1e887ed0f62531c25d847116e6456418185290a4e4744186430386063ca62b88e699cd22ccc0eb8bc09cd3076c0ec8ace8607396c734830296e7073c25d84710b46169c867941b02b6155c0b390f3033e14eca51875527ca1e043049511040a3954561cac315be075c5b84ac383b60764561430395c2075c5b9415b8b46169c29a853302de056c1818f289cd339a493954c78df24d46a4b83d126a1530ea0d949707a2552434586010eba18c49a884bb0b4e168c7af853aa6a315740e752618df2506ca4b83d126a253d49f890f3012e4984a44c6130c121e029a8d48926a2160c2365351a9121be4a0d949707a212d42c190f308de4d441f986132a2152261e881cf0df2525c33c94890976479c2d393f102ce160c0d991690a6d522637c9497096a496c22590f326a21d54a4454a1875a52829b0d4ef20994c7602194c2a5bf079c1315273a11a42942128eaca4df4d8407794c69f8b069c1864fbd875a4c727c1d26f09753d8600880e68ab349cc332855925bd3d6e01e94c29213058c02741fb9dba40548098f73202200c432186910c4a0a0c375890903f53d161ce839b073e2e32745c06d007e028217dc03f29cd0bce17d82f29cbb1ec41668f449cb32c8c0eb8bb09cab39747458e590476091c72a4e8b9cba092411f8e549cb339641208f5a9cbb3974745823704863952745cfbd04723a2a72ecf831ec208f472e4f5f82c6561a734c4d5098e2b8a72dcfc51cb608ec1238e689cb7396c1208f5e9f8b3e5475982391f8955162ab81cea90b0eb4023804b290954fe3218676aa6751641b491c2aa4b54947d48fb30492398aa92d5251cfa08fc7395525848208f47eb52db859e4b6a2acc55924e5544e0c3857d0ac101c603780712abd543605a8b82a97b44cc92649fb87360e7c4fd54b78a1a45742548560a95f456417f8538a93b16cc2d88d04a9370ebc9cad119296e0e523a0c0d30e814dee76e82831ee54d7e3279220a6a313b4aa294af09754d0e1e19342a69316840a153418b4e130a997c39b073e2bf22a4c5d10a911676138859ca627061ca8886110c0e1e02980c0fb27e51c0625f85ad0a1e1c0297cc3c121de4d528b0d1612715483604c812ea313171c8c487c9226a46341c087030fd1482e1e49462a3e303ec8934f2d9dda06ec79651c7a416129a8b0d31310b543f69ba911b274d43963a695b8a0a317249804ec78e8e1f32727c2c52bf5317676391c7117d2abe31e875e867717249a44211a3fe084431c849e827f04fc1ca413b98ba04ec3d8945f01d20f4436f865f1c9e449c0e79051067643cc9f8817d0f021d1455783af2b8e0dac7f05063ab762ffc5fc834f18092abe88c8395155e0ad2828d0f302760f440e7912718ba393ca2f80e90cbe1b7c3d8833b27e205f43c0861306620254743811d26553ca688c83309c9f0f443d883b722325432557c33101ae05740df433bab1a2ad4557960114c104fe19d813e98bb04ec62e945f01d20f4489381cf0cbe43cc9f882b702fa3e947e18f291c9e1e0419885fd2a7e41447cc836b040a4d62828c13b07a231747d28fc321e6517c074865f27e21e0439e9127039e05f419883112b8e3f82794cfc31f4a04ec1e881cf02fa43cc0749127056e4fc4a2f865f18ba1e0419885fd03fe0254761826723a21a1425884b908ce011c7944fdba33a39e27e1c9ad03aa29727d2c9b103aa29827ccc19b039d3b7e886949d0b5939863a693a098bb04ec3d88e6118ba449ca2f80e907a20ad432f90f327e23b7c72787810bfa1d141ca83b106d6082c74895bb1e2f07bc7b54edf8276449c07490f3056e0f440e7817d27e2517c32f82b51cc21ec43c085fd0c22184c3a283950762571c76f819b06623c5c02284b11e5346747434f178276449ca2f80e907a2073c0be865f21e64fc43c086110c260cc473082b70bfa1ec415a8745072a0ec4ae38edf033647443a182670d0a12dc25884b90b5a119c2e5804723e246747244edf9d86458404a804521f9) (q (ReplayFast.packedGroup 6 0x37d46c9c5530f09339e21284311be131c670d84251aad24461c8838d0682094411a85a904d654ec48886410cf6195c32d856718e258e47234c719ca20e341c883411b8237141c9838d05761ec46d18d931b720c742a38c7119ce1b946714da3a3b2214445793531b3131c6634876918e128e670084191ac524460f28391071a0d04128826b0c6654ec3da87b32c22185413585a907be159c1c8838d068224446d1963b1472358470584191bfd28e63d88a3906360c8c6cd563b9a9636c420c8dae92230f7c1c8838d068208d42088683122258e46df85a907be159c3d88e47063628e65248769147158e63d787b10fed24466d68d9b1bbe24446f64da38b520f7c2b38391071a0d043d88a3314f22a343ba8ded1b7a0c646d15637ac6e355c70284191be958deb1b8d51084637c2b1bc415085e354aa9dc7b30f6254eab18d6311bea10a47075633ac66377ab1ac7951c8558ce3ca8e08ac6310b42198df2ac5f385c3c78de0ac5b37fc3c78ddc84a3094492f56259bde1e3c7234251833a0942b0bc4ad1be5094612d8251082258942ae96172c065894128841104b61574b039616ac4b0944b129616ac5758ac20e84291be158ae70184171be558a61c6962782460742b01d6031bc558960ce8dc50842372ab11c4fd07f1585e12f8dcc84a3097c1288dccac1f16942d4960ea4bf0e340e74251846a094412d925f2c2d58863cc8e04ac3f1e3c705561d9bbe01946d6561b8f1e1e346f1525f9092497c6d556198f1e376292fcdc124be36643d8878f1bb21e646e583490aae37148e6877eac2f096c12f889b1b9a37043ca8dd30f32372c2938dc30c3a0fb429580371b0558563898dc52c2719846e856118f6a1ecc0f283dd0c7e1852310c62108f60f9ab07c63d0a6558363c78e3eac0f1e643c68decac035804b01c78f1c4d5806293878f1c8557fe70e940d1c1d57567038df70832356277bc61d0c3637f2779cef7082e3bca2f0c5e125d1549ea938b630d662d3aa93c6ad0d562d429a9c0630a8e101299bc7110d220a0c35b52bda3224a46254915c98a331449a99106a2b711c48ad5137805a188c1f64eb985fe44da74fce9f1d723aaa8e6c31322ed426e80d9001082a3fc275cd073085e426a74fce9f1d7210648414e9f882a108c74f5189846e3eea873c313109245da802c4410ab93efe32a91cc9f0b00e495e4f638c9a239a746d1a10809397e2d385a30a652d1672f8b45098e2d3a72fc4d5099e3472567cacf1cbe3a3411b8e6c959f2b3c121823d1ec52b3e7c282391f7d244e26984d916811c762de857521cd1afe9ff86d30f6a4a422edc4eb0bd517661668365266d148e48c9522851b16d4566828d0a461ebc80284e709c61764a268ad7159e2b4c2b8866f0bb653e4564839906ba0f4c448880b21e61e843b78aca8bb716d45669005051a148c2738ad709c62b3c33785d90bb61a7c368871d158a244c40795fe863f11c43d7918901d2517c36686bf0e063b7a146c5b5159a16d480285d908e2148c3d785af063e2b1488a86d1051917661df83c1158e4a3456d431f8b6a57fc44688c521c2223c1cd85230f5e40142c785890b1a161c2ec913d2baa51345638adb21e62b4c13883d1159620141ab876f2a4e0c7c2a555ff87360f4c1ab90f3159557961a783d2abb319ec39955d5a6f24d5456593f715a5573e38184baa5e70d7497c52618d9a1d5c3e84231a4c210c42128fe2845b08b411585f925e5082e104820b001617e411853cd8b924f32a23c72d288d486e1b4921aa9c70554a7154bb8b6652eaae1c5bd275d50a601a942891a700d44694321878a0c82437c39f10dd22261e28888ab770f1463355b98aaa55eaad9ce9708523acaad7c163040a0c1a0b7c15302dd568e10a8fb8831f063cad0c4f52b1b03ec09755898a5252c2ac3d38715e1560e96f868aaaf701dc2075575802a002c06f54b98cd21852989c04707f149867f484191fed09ee30a827b29712dce93781c99d2e4c4c759418f82b6175c0c7871f29f21fe20c9ce7d1cea105c73b418f83924facaba815b0bae1fe4a7c875b0b8e1ca439684bf0b4e063c0b392610a75063e25f85a70982171c9f5818f058244f40c9826716e555d60e4815b0bae13b43fc94f90eb6171c38f84bf0982169c0b38537087e14eaab6c3b10fa155a62e9937e832744e40c99190a8370794a0d555f8b9e1f42179d35905e637346a682411b5553be2d584ba8ab316cc2d88c1a8a4716cc2da8ad8839300bc083855902b6175c3fc91ed076253e43ad85c7298e1ae48868729015a222c29192df0391148e9d685228393486c0e452db8a224b6a802c5b50b622b422acc15b0bae041c07f802f02ce0da487987f923da4eb41d894f90b8e1ca439686c7221a15645618e6926b246748ac90051cf210c47f245598b0611bc0d583f30ab14e5621890748393041407f8331272a14440e492daa98f1b24a7c54c3808e14e2a57c963098e257aa50c3e30c22181c3be855ea33b1354263919ca9130eb4102831105ee0c1aa42c3e30c22181c3be8566a4df49bc83e84192129506e0f48298a7cb49bc74b9313882e3a8a937c425086241b236dc6390db547a65a984c71691467656890d183b22cd2184c62f0c660c22867c1d716453f6e026948491571dac5db42f7875a0bda3bbcfdb233a046c72445598542) (ReplayFast.packedGroup 6 0x19a48c896111f1a46c46ac842b085e38446a38e1aa36310448c8866907260e341c88431085a10a46ab8d471aa93e3620891910cd20e4c1c683911aa237dc21b84391be637d46a3d1552b72154ca1e4cd3949e14144ad4305860a32da2f9c0551ca10c161018253049e17cc0f287670c7a0c14334925f19a63844b1e8de099a716942d488470a6519166f587931bc50c161828203049e094c0f2863f2c221d9c3338ddf2c3e381a2f9c203060a07942f9863d0ece37122f9d6430406094c11a81e50be6191465b86690ece584430b8dcd0e2a19dc47a91331956370a65bc3051b8932ae0168f8c8c8b1914557c6391b9d191632283050406093c0f296330ecf1ed43d983df29711916182820304a61ed43d981e51c0e38ac1ef86690c7218522f9c20304a6093c18296430c82584412881e50be60c143da85ab0b4a079491986451b8a37646e783df0c7246ba2f9c5f30e2a37322f9c5ab098a169434f849f0c821ed43d985f508f617cca43861507be11a453a45f59bba37dc3ca8dfc8be716ac26285a50d3e127c2f985f5005a11ec1f5889f11fa1ad46e686450ece38246f58e4312221e642a98e208ecf1d342d287b10b5232dc65587670a6615dc4888e310f2a37b2182c203049e094c1288cd31ab2353cb1d8cd304a248dc6a891b10406094c6ac8647049e353c11a87b30f5e1e546af8d63155e0c14b1c8d470e1a4afa91bc20307f61ed42d587b307ba18fc8e584bb0406093c1c38391246d46c6101825304a2334c6ac83fb049e0e1c1c88417236210846a88d551aae48de2938529061648da669ccd32467080c1298dcc9b7b179c8f64cd38406334cb0886671b7a1e543cc9600a3671c4c6e84dbd8406334cb088667049e586c6f64cd39b86016411a8c979ca2204c899929c92231ecc3d886670ef522be3d987b10529186e1ee81e50c7e16943da85ab235e36f435b87871b75080e6d582510406353214ac6650aa61dea101c91104060a54212805724650a56101884911e6214440c884b2266244432488af046a1ecc3d78295192e48ec66996110c7e0f743da85ab0b4a07948d9861b1c1238848d7878d1c8548ee64b86b71dee498a64bcc970d6e3bdc91d8dfd0f2637d294ec61d2475325e3d987af19a64a7464b843d1b894a76a1b8e09248f1e4c7024c978c7e0e4c1c385a50b52246c29b829d192d0a5648888af03ca1adc14a83dd0c7e491a705c7871c1549de30d8dd2a36746cc21b96150ced46ce3da85ab0b4a380c70a91af23650a5645786b70406212447988511032212c8998911046a3bdc14a9263a4c610dc2188df2a4c7370c324867700ae00b4a1c808309a2371a14ac8af0d6e080c425913312223bdc14a923b8862493214ac7af0f6238042f387f8840724444578295086e10e421884251b961adc91d82031b860f740f29246a4ab1e1c71f52478f6a16ac2d28dc51ba646bc8da523b9b86371c91bd1ff08a301341c9838708a10a5611a88af12220a5417ec64900ae088418987b30f62370c35b8dd3246e1e1c3c98dd91b961df4a2482fd1b8948de30e94bd11e91ade3d987af19a50a5648888af046a1ed42d587b30b4a1ebc0f283dd0c7e001c8d78dd90f0e334c6e94007800e584432480571b8a0bf46e9929d05290bf63d787b10c361e1c3c986771bb2372c386865f1bb637443fa92370bce371a14ac5310a4e360c45f8dca800f584402b88f32342001c6e8866125323712003c2951b8e1c4c003429591ee20644798087052a045c6b542958c7e4b949708dc4800f23dc40c88f511f618fc1ee80570c9207843da85ab0b4a079417e86b70106001c01380291ad6360c14a8dcf0c321a4491b88e91b8a46bc2988dd90e76374a35bd1ff04fe584408c8d6b052a373c30c8691246e1adc6e284790812456217ec2fd1b0600a49234dbf902246849318fbe99a70bfc5574c9785fa47fa488c8af04ba3732228d2fb08a20a72457c8af04a209aa457d6431b8209441c683910b52079431995cb115e19ec32c867d0686244464b85790abd325e3d89639192e336466987691c8d325e3d8835719fa1dac7234a49992e33141a98c9c9223079431995cb12223714211841f2c7201341c98387072238a470c85290a4e503c96e830b053a47fa488d63914723832457c1e50c66572cb218dc1122209443da87b32c2218544578df1005a2924208842b1c061a143978e0c949308d43d987b124ee36c4705925510a22064a0548af915e106495a8dd907220e341a182350f6229246df8683151a1dac5194dbfac7236fa524c31b14921da491d52b58f661ec493b523ba56a3efa457c2350f661ec46d78655115e37fc3bd877d0a7e155c189963722ee48eca0948af9b5e195411a838d07221d8492a831b0686214445787b1149201643b48e01080658e420f872f1be5590e1288d4cab971ed43d983df2b9559063da85ab0b4a37fc6f8963f87be46ba6b2c02700523592b1ec7951c2958ee3cc8d56ac371e1cb0d85271bd558d63d787b1288a586ab0bc48107d54d4e33096112c2d4bae2568d5c9ca310c49754da380ae0f7c3da87b30f620794b0886150c7a368cb1a87850aa61ecc3d885a90efa158a6d1cda30f661ec47188df71c5e1e1401680850aa6204c70d9133249d368e3d987b11b4638c46fb8785085e154c70d4da38f661ec421c84311bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x302c4e88c1d0aee15fc30a8c150cb219e43b487f51c8d15f60008dc688bf00ccb0b42bf8e523862031c7951ae100263c98008800300042b48051000215a42d285a90a6500263cc8dea80032274000800900c61e546f140638012000444e8dbd0f2a37ba004c2bf001238c470d87b3071a1ec403185f92a8a1dea031c2bf001238c444e8e1b1bee000400282030f6a1ecc0f2806308be199c48886151ade15f44e6445f9bca0014101838d072236d42ec8d5908be06746cf83411ade49aa2ecc065005a08f491e884911f206646cf40638e8e1762000cd7b0f62000430e86191dee37d46fc94471c0100061c68ce711ea23cc47b91332342206463880011bfa018cafa8d5e80c7191c9f64001a3420afc002820303ca18f49778063000237fc6c38d4b08be354402c92969a9746843da87b3139a185433391d31b5d000600283ed00024a62673cc710c8e0014101838d1ba64bbc03186770e1a083c7008d91006e0fb4452881b19ce57d46b14ce780b23942031c20325de191c44e82bf000a339c6f68ddd1b0a00dc1f6889b2342352c88189111b3614fc03184029a97191c1fd8005071a1ec41c8961d1b5a100c120853f1a9e1dfc0ce834099cf0e34124823f19ce57d46a54ce7947235842bc891094730e34afa489d9472227265bc7b30f62199c19a877c94731adc2d285a9034a14ea44ec2bf07f6001410187b30f6216a46fa8e270d6e388444e8d8b009217e43bd91dd0ef922761fd87b30b521ec4885889d1b6517662d285a90a750afe67385d9001232dc51c86b71b12002492f8203033a1adc32883d70b4a16a47178d590c4e1cec6c6889b0a7601242fc863925e238ac6da81e111ce1a447168727057d36363138005249936263c38dd2996f002465b8e1a99cf339c6bdc0091b9935be1c695f52aa5339e3c78dc0947335146fb48218f0e083c67345d9947232dc41085d8809301249664ce78d6e388265bc78718e301447104a398012386c1078e3290431adc2fbc7612c6a58922ecc009041e0afe71987871c89083e3d787b1288902be3c48dd28013002422e85a90b4a14cc028c20325de55da004c2030d1a1cbc6ed4005882201440048005015e4564b1b820f057e02f451c449f8f6a1ebc39586d2857f0afc20f84191be50afe6aa84131aa1083e0048411015e456402880052c6e354c6f8842b1c0602f470640af800a1044101820f1f16584432b868d015e1b2c96e8e5a841f001402881d3041e0afa05ec5e701790afe3d787b11c1a0a5639787f6841f080c00281d300120144b1b820f09f64912107c009000a074c51c80bd8f5e1ec405e41d3840616ac2d284a1285e127a05ec72f0fe902be10185ab0b4a02bc7c584a10e561292057c393070e515a002c0af0012014420882032baa35647038f8b1f3e4564211841f04fe0b5c23c8c711c224bec2948d711b1a359408b81bb017a00144168820815f00240288203070e1ec40578f9f03a6109421c8e050a4e15e470485d90efe382a0e9c0af070e1ec46a984211aae149c2bc8d5f0bb21dfc65b40af99ce354c20b8d5080130e34004806700d2074a004c03f00a2080c00485ff041e104405083dd0c0e58a4208838707220a54b1582232452381c6fb84131c2100262088203007e02841c985ab070e0e4400480af057e17dc6a48f9e857f080c01f841100a216ac1c980a1001202bc6e38dc308263712057d427024602ba004c203007e1044050805107260e1c1c683910b52079401181331f1a17dca13812321520b5c7ad8143033605fcad382bf053a0abca068dcb1b2636c46b78d7b1be236240f0805d07aa00226c9c4151b8517de2088203007e028402883930b560e1c2d282951f16456406a932509461a3434f85f71b26380c2108e109b2710cc20d8e068bef381470d841d2bfd0a5614a85f71c0a104c70745f7884e105470142959be237cc20d8df480a3104402882950bee080c7458d9309d245646e150a984060e4c1c38209041e18e414e4f8d833a068c0a14d9380a20a542fb83051b2658c40d383492c59364e14a85f7060a080c12983df0f6a16ac1c385a5072216a40f2863f1f3e46bc0b38d490a6e461485484331b95352629382229a8f069c6e54295860a014421b843904060a547c58d470f1e1e1cb0d86b71c2a11447104d4787be07942d287b50b5618fc8d782031f16389c2288e16852b1ecc3d88df51a8a0a546ff4d458f1e1e1c6ee86b71bf917de0f280511aa218fc1ef85a50f6a16ac8d78d610822094c6ac8d450bee35526a2c4331aae149c47fc7871abd17de1018f8b0c7e0e4c1c39437081b246c14e405187be1ed43d981e500a218542068051060a10b421884111a9a07941ef820307260e442d4803f1d1608346e5819d0346050c0119373100d088e0d181a7061501461828429085a10c41f284110c7a01446aa96311c2a069c3ca8de080a318f431c861d07aa12bc47f805100ee01e40368d491a96355c6ad8d5f1a8a19242568d5d0d220aa411188af1ac1088e0f0873b064617dc429822291ff18f41f285a50b5250542fc840f095e18f431c88ff1aae357c2a98cb78f0e358247fc3df04060e4c2d5838703ca4d94057829d004605bc10443059b9a094e0f286332b9509463d987b10cca364a127c53d11fe4642101c393071a0e44128820304a6093c1828411196e) (ReplayFast.packedGroup 6 0x146000805104a63712028c57d00c637340288d4c821f0f7c3da87b303ca18e4b09861480a328e41ef8033098a074c3d981e500a208fc3c9878d1c6e390c297810f0cca1af211fc3df0f6a16ac2d281e51c3a388431c8787235e389a031c063049e08fc1f58e2c847f0e3411f82fd1bf508fe101838d072208fc29e8445069206740d38344888b079411f960f0ecd08fe01983df000a1ed43d981e51ba2198430a863d047e36ec22287931b6511162d285a9034614ea11fc445047e374c6e087931a8d111632487150c3219dc47a91330c42374a1f5c38d05fb12e40e8424f80c60f7c3da87b303ca35646ae86610c2a18f46af820f8f0e1e4c6b088af1aad018e6a68033098a074c00280630c7a1c4436f869f098a16942d48dc30e6611ec68e844d0a65018e01987110dbe1a7c1ef84c503a600143da87b303ca18546e1873308f6102468e40338afa094c6e6800105fa00cc6f893531bf500ce17e806300660004107824f1aa6377c51c9620841f083c127c44925d5083e35b80011aa6382451c9246806715f417e806300660014101824f0d6e12b471e83eb0e1a390410787931c3d0fae1f58db908be50821f5c53d066a4952127c2fd00c6116425684450cda0014101838d072237a412483eb108e093c1a08da11b722fec18e8da288b30bf403184ad1c3e1e646f443eb8cca583217ec06300661864336800504061a44387864309ba15f417e8dc31a9a3704aa983d5005a0fac33b913311ee20642f98d990aaa372c3c98899281611646e945558f6211142aa8c131392157460688e90ee2376222cc20303ca18f4977845887d7190c38786910c32001410188f5120619dca10824907d636b217ec57d09ba00cc387862711e6212417e43eba4da477a17ec0051a9a0fac6d5824105f9189e01980051a9a0fac2fbd4211b5515f60008dc489bb00046e2844984060e34224445f91ea44cc89b44598ece35f2019c0011b8a094c6e684ad00650f9e71b8787115e4092019c20307260e3401983e704060e346d582411a9a112622496271d1500ce019800103ca37e431c83ed9a8a5902019c03307be00143da85ab0b4a07946e88dcf0c8618e495d91af0e1a37642fb8ddb0f1a2082019c005040623d48998dcf285e35ac019943908f214bc3968dda87d7080c1c9838d07cf45548ef40638002380c1298e1100c6000470182531c220f7c3da85ab0b4a079431e91af0d6e58ba087c7b50f5e1b6a031ce150f0e1e4c70b88af1c1d00062be820307da000431991a90e46376a000cdc30406000423d847d00c638aca178d7080c70fb46e1800108fa0f9a000cdcd0002074c087852f07da370c1fd800504060fac41280632566226c44f91a11186046c8e984dd0e2a36da087cdcd07da043c1f3c00107f616ac25e8063840620946b58dab008a018c00083fb0406090411f8d4d1b82019c09083e6821f0fb46e180630002116439b870d021e001410187b31b9e37346bc862308be209444d8dab2342090411f8fbf1a9a370429f9185253646da22cc3ed0e3e376a087c05f021e1162297c7b50f5e57ba1f6c3fb000253ba1f5c5ab09790f9e05081a708c90d0e6a28dfe857f195ca77406380c6370a106c72329dd018e00081d307ae001410187b50f661ebc3d881e500c600dc15f8623041a18cc1a1847b1816306c4e889cf183a0fac30a889b0c82195c32c867918321c443508e3f0ec6239a1a1c20d0c660afc3118063006e05140008005040655dc1f6889b114a468440d83431aaa118c0ce92cf1b3a241c70b434380b20212106c063028a16942d49407057e188c03180370002074c1eb800504061ed43d987af0f62079410683431c2211ec60d89d1139e30741f58c190d42185444d87110c82212471688e72396197c6da8e310ee645da1a1c20d057e00040e982030afa11ec38a8c18841b018c002870d07ce1c3415f862300c600dc00081d307f6001410187b303ca384423d8c0b13a20fac234889f007e23f4106827f24ce51fc71642bf80c600040e980050f6a1ebc1a18e130c721b4c38682bf1c220f9e32392be8687018c0a2957700c6051400081d3000a16942d4853b0c7a1adc1f381e50f6616ac3da8203000a0fec31e83430aee15d44e68c0b181e18542668c110dee12ea1a1c6b70c7a0fec10187b50b561ecc1c687b1072214bc3b0862713aa30843b58bfd0686472c25d46278ec21ed43d9838d0f620e443b4876f13c630041a185d9a39653ba297cdd90f624a146e643e98f6238ac942902487cf1ed43d787b10c8e4afc38687130da638ec6f38e350fea1e3c95792d92049018e00081d3000a080c2d287af0f6216a46c192ef0a6615f4031803308fa302c4e88c1d07d215dc2bf889b2266305442488f50ed2176431383e70c8e14bc38687f51bb5189e3da87b30f5e079431986150cb219e436990248bb3001455785d907cf1ec471889110efe47346da40638afa080c6c192ef0b521694299800103a600143d987af0f6223e431380630d3e11ec6058c1d07ce15dc2bf9133182a23d43b48aaf1c6638c43fa929b0e652abe32387152575018e1018063155e0122031c20325de31c447c8ce7285e018c6b64ce79bce1e547154c71840638dca178d728c4f18743138e2e91f31764101889d9ad650bc6e745d98c66001410187b50f661ebc3d881e508f6)) (q (ReplayFast.packedGroup 6 0x42a127c509049e0afa19ac3df1fe90bfe1ef83dd066a0bfc7fa4335802617fc00c810b0822028430383df07ba1a247fa84f503910bfe80884171fcd072680184131fcd042e1ee83df03920bcc20886070bfe1a141ee83df0392042c179872f1d3d0bce9378423087210bc83741c982160bcc19a872f05fe072219ac3dd07be3a7a17fc3df07ba0bfc129c41508423a62085c10b04a507261ef83dd03910c1630686070bfe1844a5f8a970d522ad2179c5ff0c0e104417983dd07be4f943428eb285e717fc303841107be0c1420a82f2860b0f741ef84110c0e17fc7498e9708421a1474c42ff9d260bf62168ea485e710b43428ea4857f18342ff85ed0b821b4a129c3df07ba094c74b8ea308263ab2129c3df07ba094c20f842b20d9094e1ef83dd20ea10648464251879a0742127c3e107c617942d641d387ba074a124c72f0d09042e08583df07ba0924749841b1d29092621384151d41042e217810a847f16ec982941e8463026c233420f87be0f842768118840713bc0c941d39bea44320c9c3df07c203ec25e41198df212ea087c7b12219042e1ef83dd086a108c8354063807652b2028d0190a8e3d3a024c5f90c061b5a019c10b00fd00261188192800f0ea435585b30f79001631a87c123f100060198007000a383c000961104063e7c0248de105fe38543c98789001101263c887990013385c32c8e10800b080c000863f1f160e4c1c380510002002402482031f3e0bfc9779611000a1154229843d00c6000422980490f323732031c7b11b0a37946a78ddf2c0e199c6d688bf048208fa026cdef0f3238ca024c20300023e2c024820300124bbc0198d8b00023e7c17f8de32c221904002915908aa114c21e8d571c363814014824900b24752024c393070e1254249829c8013080c0008033001218fc02485a50b5214da004c0330002018c22980090c8a3792004c00100c6114c019800900660132004c79500123882026c04d1c5d018e1018001070e18fc7c5839300a350d4206404d8f2e386a019c001000e080c7c584511b8d001e00082031f3e0e1c1c880071a920004b0880330cca1314028403380660134b0380332c06013600380010c7e080c2d285a9230a018a019c007000200cc22d8dcc80670c1401980012c22080c7cf8f8b22b201340b38387072216a418585271b9a1964346855f0d960fa46f387911c3901360009159000e080c31f85a9230a01240d38920800f001c12780071b8a0794000863f0ece013430d80012c2219848d982031f3e083c0f2863f0ece19b4087811907ba16943da85ab235e013417f80330c82001402b81d30106206447b92770ced083e10180011f3e013417f80071aa6357c129820f1ab10136003804d049f0c146e2404d800e3714000863f07ba1ed42d585a503ca46bcb0c8dc0800f0fec26287b500020f743d9863f0bb200cc00096110406001c0268dcf1b9a50bc32b8d6b0f5a3742026c3fb098a0afc6ac4007800e353433683fb00025844335803304063e7c00287b100b2043c026823f0232020c013889c823300cc1018119113908fe40890e71b7d013601982031b6e36e4a1792b11acd001e0268dab040600047cf866d021e584432f83fb000a37643c780071b81074e33680010c7e080c01481d3285e40946c7878f0092379a0e9c0010c7e080c0138d650092074a026c0012c22197c1018f9f1ac21e3c6a782ff11fd00ce0198d4d040600047c5869f07260e1c14e84c5047e00041018f9f009a0f742d583910b52079425e8067014e457c7af82a1028508fe10180011f16110c74580d522b1014632f94ee80671a7c028803283a735c46bb878f1ad9014626280012c22014412986610e65014600084c52c220afc00084c50c7e0f743d981e528fe1cca019c03300f61a7c26280012c22074c182824f00a211b411f424f8e22373432b8dd080a3195c02841d3806601ec34f84c50cda1c540e9823f800218fc00282030b5616942d491591822128caa98eb9009224820e9c66d006601ec26280012c2210242364063809214da019c0012c22018c3318033087e115c32082031f3e00140e987150c32043c33b88f3234237148e98daa83a7000401984571b99043e03d8393071a0bccaa94063800200cc21f8051898a53ba019c07b0d3e1314000961104063e7c31f8005072616ac1c3838d072207948ac95890a4e0c2c0198253060a1d9c33087330e2a0bcc6084033898a53bc1c380010a4e080c7cf83910b561a7c26291592b120c2c7c585a50946035403d9611000a0e4c1c686570cc604741798ae0800315f41298dcd03ca15f403187670c7a080c29e800104a6014403d8033098a074c002810f08f6374c11f9553066a46d211fcc0b0f0e11bc4578dd8821f07942be80630ece18f412985f50afa018c101853d066a0d0a031cdc30066000400280510afa094c6e68715195644cc47a85f68003373c0318033040650bc000847d1ad500060f2857d0c72094c00083ed1bed018e6e1857d04a63734028802d00f615f41298033098a08fc23781d3000a080c3d8861d232e226c899884911ea018c60e824f0a5e043c386953e849f018c2be8051049e36dc324805704420c4c3b582512049093e2be81e50ece18f41f3423f806613140e980050406302c031c57d04a601440f28dcd1b9e090431c87671b55) (ReplayFast.packedGroup 6 0x579a107d45f21e6155208cc20f149e042c2b4811909ce29542d8822307a2516c3f6815b14d6287446b892d1176177c2e893f114b50fa63639388860b16cc2d88a9c8447131408cc3df07c20462101c5b50b62268a00cc01914c100861e481852529006600c845f1f4a47c44b64019892e28940108ab508922aec1e0801921ee248c11890e10af9008624b849f1449006624b8a250406181c308874704462ad41608fa512da00648f88abb04621dec3fe8aa30ed21034799401984462ad424b8a2505823e944b685d913621d1c10180190bea10341f4401984462ad424b8a25058226c40098021003e00647d2896d0bb22a4c2dc839d0406183430385ff0c221fb455d83c104622a8c9aa8935106a06f405c94c7298108c61ef818727ee5212111c49707be0f7411882230b0611ac04d84588447088c1f58a9684471d1c118822313ee0e7c2fb93868447125c5128305092e28941d68a7d0216125c512820307be0f7400481a7034602641118f23059a52d2118c23107d70fac251896c87d7125c5128f3b1f4908c624b8a2504620c1622a896c84631edc0098021003e0064549861b07d60c1434f8747092e289430385ff0462059c2c1948b0d15186e0098021003e006454985b7073e1ef42fbc92f101e43cc52083bd06ae0f4a22fc49708bd13f62628192892f13f455a874d092e26c427e8ab50b76080c1ae90e506ee111224bc4fd05ae17fc30883dd07c6058424b45f5876a1b243e545f3876a4ca22ecc4ff068b172c1a2449f82ce127a2bed355154508c6085823114f9159e364947889fb1ebc1f083e309f9157e3649442892f1d7c21f44698bfe184401793c10ebd117e0178a24889300bc4d8443f8b9214ea101c43f0892125c5128469033e069c1b2836908be276c2aa82030c0e17fc1ef83dd082219d43458ebd210e106484f45558c0e18443c0877d0a5f0f449f84469828a1124530846906ae0d8452089db030a02640d44469828a10fc2248469136206ec30385ff07be0f7429781a90136026453e89db0d1619d482190371dda104c092904a8a5f10fc224860707be18441ee819d030a061c520878115461dbc8238e8f207a1064101c20314f9125e0a2843f14c215a430383df0c220f741ae85830af229f45518497033e06740c28a410f021dbc8238e8f083240f224bc35d07c20f8c24b87af09fb171c2d6446994c215a42ff83df0c220f8c9e084dd156a2a5c2db846914820d5c0178a250ebe1d3446b852312521d843b7880b15461e8c27e819f0acd11a69e08ab509ba2a5c2db802f14c22ad42b4860d0c0e17fc1ef861107ba28943af835d0e9a235c494880b0f4619b427e81a706ce276c33a867114fa52fc282846889fb19b41ef83dd208a40ec83384170ffe29f4282809b08d113762e693bc897b4e9c354892b1172121a251c4e90325127e1ee83e30eb6171c29d4449887e05144b6844908b2067c1a68a610ad23e949e08497956a0b5c2ff861107ba0f8c3af874d08be148c2d7853a88bf1d841ef83e3039e43cc2b383d11a6a290222cc45912d911264b6844908b3289422ac02f1f4911264b6814514c20d7416b86070bfe18447d293c1156a1d7c3a690670ff20f449f890f3154629043c0876f089111463fe813a889b0d6410a8fc088932ad42ff8611144a1d7c3a6835320c911161cf936a887f10fc22283e3021629f41ee93cd089110fe0a2843e888b042c53e81450c0e17fc1ef861107ba0f8c29c93cd0ebe11341b48444889b3e944b64449828a042c53e8fa50366026c4b644458462026c343846a887f0f741f185c70a6910363d783e107ba0f8c2e385250a650fb6a2c91c287d72ad435989f687d327dc009801f152e039c05c8eca87cf46042ef423187be0f742828230868b0f841ee93d284bf16f42f584f104be181c2ff868509d647921a1c5c10fde17a219ace7f022e3b8217fc4b10be1097e12f85c10f5e443212fc10b05fe0cd44af8a4f03aa26742e1810f04bd0cd61ef83dd09d6119217fc2ff07be0f7419a850308c90cd692e810b149e2a0c6288a872616282c8f88a8d0dca064c26284fd21f229d217fd37d0fe61fc417f825f0a0e064a17fc3df07ba1404232425f821617fc1ef83e10c220f8c4af8a4f150e07544ce90f329424f1c2e18a330efe29e450f875f0b5a1dbc3a68e42849f16fc9d8405180a23fd2124cff91ede0a0c76c410b8216097c20d8249049e0f747f2424f8216097c210824907ba3fa42088343049d097e1ee824907be3f8a124c24f0216105421684270822181c2ff83df1fe609247fb41d387ba074a127c3df07ba426a0e9c1d3082a108484441d387be0f74839842d214107262e185ec82170f7419a81c905fe042c127826104b20cd411a8fd51f6201940e9883d109246848bb91d9062640647d8865500ca181c30891ab0f01074e1ee82ff0216093c7f3825f1ee6074c80982611faa08d4a1d91bd03ee09fc7938edd024a0584ad443438c0e17fc12442bf832a0732127c335049e105c808424f87ba3f9a0e9c10b0822074c0928499049d074e0e982bf0e561cb485c42bf87c20afc24b83e30b5a18342ff87af070e0e4c00082970da9074e15f8497066a105c0e942bf857e1044127c343049e1cb485c8335082e0f74841424f8c1a17fc36987af049d0d0e2ff872b093e093a15fc2ff0132))) (q (q (ReplayFast.packedGroup 6 0x1a543308242804f014c01380328c7f0f042ea931b0a9918f6397868c82731e0472e877a8027004c09c431f80260c7a13dc01304f5189e0098f5e8c43004ca4d461f80264c7230ec0130e01062e009818a8c37004cab742a180260a8230ac0132bd1184600995648c1b004c3794607802651fa2ffc0132aa917de00995108beb004ca8c45d980264072198c0130661040600981008b57004ca4a45a5802651da27ec0132289126600986bc892f004c9fc44438026450a1c9c0130d750e46009914686c7004c9b943098026476a15cc01323190a5600991868487004c30a40238026008a106c3d71ec507ee09194e6815f01040368443081e51341fc40019bb600042c091ec800302bc0008dc10f32372a05ec0bd03f630bc3548c3483f71acc3558cb2817b32d461b86ad198500066e680af1bb61ed43d987af041a0c24ade81fb017a58e41b180011b82369414a8d4d1b8e090c15c436380264b7caa642b997ee10ac20f8dc324b637120fdcddb015e16a43d787b3061256f42d281fb002600043da87b305710c2600980010f6a1ecc1c3839106120ae615c95cb0c2a19741b182630d190d8e33d84fc85731824ac1420d9b9a376c1068ddb2c721ebc3d887f9017a0ae4957923485731c8c05e94ee852b00046e08da505ca374a106c5a50f5e1ec43fb91ed0e5e17aa101c62d03a71ca436a40af815e37341018dab196e074c6ec878d1b95080e10f82031a9a00ac02b823b0c92350c106834d0f4a0e340e98dcb0872073c042878d02e2065c4698d82843f00046d2420d8002187c6d24203871a3e62057c38d015e20740e740af9bb61ed41c9838d0b4a1ec42d4820d0cb6080c057872f017a484496385328407196c25c872305721c2a057c65b0b4a16a414a8203052a00043da8393070e16943d787b10932098411a80010f62372c6d58dc71b4a37446a68dcf0c9e015c21a802b0d22189410f8d7900e6454c24b855d1bb202bc1b187890ed6374c544862f2b950d8e0f0822114623364425876311d102be3d987af06c656f405744978002369401580570b52158ca9d831327c6021214ad22324bd08366ed8295017a083405e87b50b561ec425d8657092d0a566ed87b507260e342d287af0f620a5439186570fea1c2c15c84b10bd50a566ed87b10f5e16ac14a84ba89fb1a34391872f29dd126631687290fea1b543698297093217aa261ce8d1079128e0d192c28407496c9148532809b37bc026953b1c8e1e2c3c88e45040638a2026cdef00021ecc1c387af0f620e44719804d0f2a58947148e450efa17e4251420380021ecc1c387af0722080cade44a3840647e224fc5f90ef504f609e81410702070a234c50d0aea14ca1c2c6f928d9043e1c78385060d030e00980c31ec1042e00980cb245d007e1cc937680330f240c283652529004e087810b0026007c00c84a303b6250a085c013021510fe07c927a8217043c4cc84a302150f863fe859e87bf0f34983401380260f7c1f080fb09850f8e49d88bb0ada177a1eec5d326e90c1678a9609205509161f39378823348b408c82370489097e2d9823191ae15b4993420f8506401a0e9c38d23a1064e88d938682333ea411d8fd68027004c085c019003f160412f40138dbe083c00f801303a6042c0ed81d3021e128c4cc410f84620584234410b8ba60f741f1896312b616c41e087db03b224ec4a188bb0bbe15a408593cd12bd004e00981930232083c087895b07ba0f8c0ec93cd1285046610784cf03b62952087d4af099e135453a401f821e046400f8a70840714ac18341d38026064a00fc013021e04640ed819312f9004e0878119002629c427a81db12f9004e2e9820f021e1c9c390801f098a046436f83df00264fdc0e987db127622ec2ef85692941074e1e083c51459004e2e98013041e043c3938721003e1c9426282030bbe074c18281db03b200bc24f43058ada296a101c10f0dbe236c87084fc803f0c149c482028027043c39087250e4e131410781190dbe17fc3088013060a1d7c00f8a71143a29ac2e988d70e9a248c49690cd21c222ec3ea878d0bbd007e2ff86110ebe0c1400f823187ba0f8c0b0843e803f07640ed8119137e26e44c6849f04620d743a681d313521da42914013a712088c00981db03b213d44a140138026007c07383df07ba29544cc89ed03ae02e46698ef31e01127e4a185051339117e0f78ece868b24943de869f2961083e107810f07c20f741a284e729610d16087871f0e42403a107c3e107ba1314a5884c50326131408783450d3e1b2c107845f12ee076c535445f8b66127c3de420f898a0f741f0810f068a1a7c365820f08be173425080b10232248c49590e110c217644ff8a7127ba53cc50b45d9821e1b7c2e984fd8fb60f041e386fd1411127e1cf83a913d9117e08781190dbe26fc4dc89830ba616cc1d486fd0f7a262449183c726b5083e27e84a2821f127c107849f08be043c2f1857d8b8e1ffa2aac4e52785128e0eb81d912b5127e3068607092d117e303860d08be125e89e870a88bf449c24b84b107be0f7422f8466892f097c00c810b021e17244ce81d723e2257a22fc6070bfe0f7c1ee8465013e1a1a22cc0f9224d11561cf93a688932d142668912823304642e4810e881b0d743a687610a45046608c81db03b247c44a143eb82b65412111c3b50d92) (ReplayFast.packedGroup 6 0x159c49f895712de25941e0839d01ba0f341e4894b12a20d5c490938e92cb03744ab8567127e0e749f890f312ca25441ab92f88acf037447a896f0c1e182430983cd07920f444a589510e1625e4372877d01c31dac81440dd944a23d41e480e11446297451288f50ace286406e8935079a0f445028a6d07ba298c8c98a328acf00bc51240dd90e6159c3a380e11446289447a80dd143a4fa49c44a1d81c2288c52e8a2511ea1a7c50e40dd94520b1451293c1028a28cc06e89e907420d4c1774a33944a0edc2e78109003a28b4a544567944a0edc2e78109003a1f44519958b0acd28ce51285cf076e1f4434f80e11446297447a8a1d94c613641e683d11439288e51288f5077603840ed83cd07920f441608a23141e28f455b8399069e0b148d3888d14631daca8f4a2d8d92506a512c0e1143f3f0c08481db27cd27360f381e91399157e1da855e943b29b45028a631407174c998422583d60ef41df8a3d044a283a4c5c1e703ca3b3c76882371da9258e87986090c02079c0f281a106d6069413385eb09d61a12489c76b0dca280a070d0d901c11dde05b93dc81c328743f7810901c24e0c2e086090c02079c00880170c26079489e90f30efa287c1a6898b12260da434389630bce1614a1f877692c718243008011002e176c12783f9081e02844b1498b8af64ce40c393f3095e1592489c60f0c121c2c87981e903ca262c53189951452286452b8a0514da06d43b5957307460b1441986e51272244c4f48f03101a0e0414f811b2bad287e3098a1d0fde1824879877d2706170430085810bb61a148bd49a594520f0c502498b821207544ea8357131626944dd839925f128762e093ae81c30424008801d01be0384368911508e2093c27285270401285e9e085c127464f824ffc36125f127361e789cc8ef71dec1a549f789e24aba2b1c9ff13ee15ec304861321e6061c3be85630b42240a504c7f7272127fe29789f7936a27dc3f889fe93ef282405781d513ee26d430786010daa182430990f30f0247c44ea894712de25943b786ab2049282e2c091e4941302bc4da81d513ee26c41e890f3039e0eb40b891f113aa2594496894d0ede43dca6d88e093ff182430990f30f02517a4c1c0b3130527de4da80af03aa47c44b949f38b02093a4f6c0fb09e6481a4f3c1eb03ca53624dac5bd12bf1604481c5ed0ee74f442f545238fe2516a057c52321e61824309877d0a5e02ba291c0af0af2143490c40afa1e6263c1ab80af0c12184c3c089a50ede3f7a057c9b521e6263c1ab80af134a1dbc30486130f0207ac0f28773135a16cc2b686890a46262c3a38167061e0e048e890188ee716042de90f30c12184c3c095c30bd64f442de85eb2bda449a057c187015d14d630080110b7a143495785350a06588a057c9b521e61dcc4d685b312be263c0f581e512061d1c0b3830f070e15e43048601268e14e405781aa920716cc1ab83bd08891dce4da857b0ee616dc4814773a1e6263c1ab89b5077a257c3b987470889257e879898f06ae26d41de898b12be11124f1ca2303b625324edc98b03b2288a4eac95103aa263a4e8c3bd077e03f450149cf945218243098a6d0efa559a4e6c6fb057503f60f381e9079a03f24e5c3990736279a4e4c7a904e21b9436249bf8fde4f824dcc68504cd26c63d883d1223126a6a148f2a93474d7c78f431d86460c747d4499f83ce07947bf91891fc109f627c827c933b079c0f28dcd1b4a08ec6d549998a061b624c6c1e503ce046411a89898c121804343498383ce07947688e4904723b3a0e9c60f0c02079c0f2811903a62b3a4bec1e51efd25de04d868a92db3dac73982391f51258e0f381e504ce4d6400489ca92bf1d344da495b95621aac4f9494394461d34558492d92e61d344a64861833e1d8a38ac5bf0e290de6495892f10c2203cad6837907a5248686e91a681c70ecc0714913a7e2073c52b890782e25712481c24f133d23fe307860101ba0ecc369941a91f3026496f48f7877a0efc50148f58f5e0edc88c44f789ee478a457c011003a037c79c80e28d731ff489a469d93861d344ef45a38d721fa41c0838b226a168c34e489f812a07fc131489d8df61faa44cc101224d21fe3ad912a90432d843b58b2a8f971f2c82a878920c11f2e3c5879121791ed6037807725451eb6a938af515f61aa457e47a5917621fa3d1c2531d251e3e00a800b01c11e1e20394408ee7059c38e46b78d6e4f5a3b3c4e925411ade35b8ce9199a290c0ed8b2d019602fc150876381f6073239bc3cd01f2072a0a0c3d1224e0cc423881408e430f3400946b7999a4f1c64d83990d6e33c42c085c314860d742f687f727824fec0a892f919c6061c30846b78b02473c6779333165a290c1e89127039e4a4c0be84fd187a4f5c0538023038233749da86b68e3f0e64979471589ca17ba380c5cb24c21ebc8ad850f08e212fc36e87010066146c3e8470188e212fc36e803329611bf620385608de711c4aa746dba24e1af625880e88d771a7ca7c401383a2004c0e746b7a27a31b2350c7ef07621f3214ac5c10fce0a543f446898e9a0d74291466b8e061bfc1214661805608e402b942b04410c7618e83191f71024604b8091004519260538043002507160e88381038919162e083b70386394c9fd81d1039e029c00942958cbe44d434a82948067)) (q (ReplayFast.packedGroup 6 0x34404e81f50b9e1d7c04c810903ce07947bf8fbb1d0e40bc015805700fe204c0b0883f135102be05787f883eb180407e861301a202742e7875f03ea038c2eb81db13c625cc496835d0b6611147ee83bd0e1507d604e80e301fa175c0fa87f921e6273a0faca670c0200440f480170c2600743d883d10c421d7c070902f015f02bc3ff4103878e43b2071c0fd01a2027408180e30b8607d40f381e50a46073c48191d1033a098a071c0d1013a170c304860103ce07941808ec30b9e258c0e180e3070247447cc84f71371040e3078601020623fc36a895b04cb1ffc81341038c02184c05785cf0ff21d7c4a1902e81fb436404e40e18e9a2862057c6090c2614bc87987812be1027606880af01c203744a889e9132a255c1d381b511f20d9c1b48a291432040c52e80fd140a09c404e82650a5e29b42e9888884cb03744ab80fd140a09c451486090c26295c3c085d104ca1fb44448a6c84cb517c4e7409d92a203744ab80fd140a23e41b48a1906ce28a44f48a63013a47c49f88a6d1066295a081c0dd0ace255a070c0af01a20384304860103ce07949f38a5d02063b0c0f381e509820992081d3e714ba43cc514899506d22864162810306421306ae185810e5e4792190c10303ce004400b81e504ce027ca1f822589e24792081ca6706d228643a686010c261d7c1a685bb0c12079c0f2934f028a570c2c087f723ca14e41e892111f32099a070c0af01a2299c4ca83ab036a03f450288f906d20d341b38a1914520b148898923233e0892057c0af01a211640708a330ac6076455888f906d216ec4a1834d08890386057810312a22604260845901fa2614138877b23e2263c1ab860903ce184c4dd877d0ed60f4c7dc888d21c20c849bc86df01c226b23bdd20b08b1040e22c810323e21dea081c0d108b247c422c80fd12a2040c2b3c5c10d3a0c02081c1d9036a130451e8ab7141e1dac47c834d06d2276c8d382c50206223222cc78512ca24fc2b381d912d102be05790f308b11e1606e893088b30eec3008011003a1e14ace889713d2265451483c514da11644e6895701be298c2b391250166299c3558ee0912f0ef44e889d48f0b23dc4d24225a3e229b2057c0d121e602bc51483c3078a28148a08a6c815f2544057856303b20892281c15b28b50346068850301ba251434e809d28c51a762e085072411140e06889c70ac618043098503075e270c3af869d06ba290c7ee450381a2271c152d0d70ac503464eb80d1138e076c07d894481a3271c527912713c21ea44eb860903ce184c0ed83c11242251406880fd0a0649ec9f989c1138a1e144e9877526223c4c6ea8fb9127a0a9444b4a4f93ae271c0ed9411149e248252ac15f291d091e9ed82471f9608e475d4247848e08ec736477b8c12079c30981eb07924fc40c2877a949f07440e68381032a06fa521d0f306d50de653386b314a10dde4be8377277e0de2520c2712af928e607d81c4946702bc4ca495b92b62ab2516c9e9132a02e45284a258d6648149c34a1f8df24faa071c5c3002200740e180e3244d24c62b18a1e86ef0d741cf905723320ddc4984a2389d61b6250ec5850bb522be1d7815f115e4ea22e7c3af0b9d28461ae844492d34e0c4b44913879a244a506c1e703ca25b2500cf8b286122a62e587d09087414c45441798a7e05e209ac135108527ee287915a937f4f044df852b239d12462868491067524662d9874d1232235a4f6c3b72abd2796016842f237d210623f862503ee210499b420f841e3b6a4efc3c329c109f62e2827c91ff254447f487f8af221fa129c42304a5168e3f685a291eb15d4955464591ea191244ec3cf113911a62de846893bb172c93049cb8c5e47e235bc6b7177526361e190fa85bf0e8416f42d9874e0b62152c2a9054908660f0821882071ea408146a587861a92362c7a90d8920ce1d08832870b139c1c243218f520c824bfc163291109ee303827a92fb0e84afc4615879618524b7c3a929c91d061b494fe8beb07ac2fa45d98796176237ec50d0aee1bf22acc7ed29f913762d985b516f2277c2ac85af12de2ba426e874102d605641c083872a2d25be2d981db180d0a563f7829492a325bc4a8496592ae24fc2b1896492f3261450281d90ac6283a4b7c3b5145925460f481eb013a244a490c9c712fe07644eb49138f5e57da43ac3cf07291c2e4a2836712a1173e1b489e68a0727ec26082c1139513061cd839d13010386304801701f627b498084f30b0a103c260409d8ace2484489809d138e0f4428193e8813b159c1e880fd0702248404e860f0c121c2c070856712261ff4281c5c10a050386304861313ba278437283c90efa03844e245038ffa0c064b7921c813b159c30786011422270428189850b9e44a49e093450e8202c40a2809d13ca1b5c506834d0fa20c04356874710ea2802281c5670c1218040f381e503b2283c2e0809912de099c2f585030d0925be304860103ce079404c85851371244e49085670c1e182430983d101fa0f243be870b206240ac4b789dd122627824b7c5670c1218040f381e50132099c342856709de56324a5c1e712fa3eec11d9020924308d44c6898903ce07949ac819b0ec6159a04ec6090c02578496f809d0d09159e06e892112f2159c4ab893f12961fbc4b2c1d912d1252e4ab893f03b2570c4b4492181ba) (q (ReplayFast.packedGroup 6 0x259c2ea9315262118769f9823f830e578a094d13d0b7206d423c8a2307b60f64905876302521874354886f047e17540c38a768c3b05c41e08a150dca061c31f8aa882531d8c0b880fb09e60f041ea83d70b8217ac2b4861d099204a421dc66f087504a62dc83d507b222cc45b848501620674094461d944615ec30e8a768ef7288c26491f112b918361ea83d90c1908fe1ea83d9099208fa31fc3db07ae175431f87db0eea24d45228a35124a115236ac5690da91c862e087f68c3b17549aa88c90c391c2e2e183b3229a00440e14701873e16dc33c46d587821a561ed83d70d291a5eac993548d2b1da49aa85d52b2519e61ea83d909a21aa498293a68cd74e1c3598649925622e42454627a6022962310ca5314ca0f541ec84d10c19187e2e185ee8c3b0f6c1eb87690a99186e86c89968c2b05844d94613813604a2308c407134d11ce23980e68c1f1aa4a0f460d8d5208fa304c1450355181e4de8a9f27b225ea300d4f90eb652ca070c5c901c214ea2ffc3c3272d17de1f885830b8a05849e68321256e144428780e3018e024433c846e8bb301cc8a945cf8b821f422d5c23723b1169603284151086490a2b3c18b039d158e39591208a6b0e6c1e944fd8b664c7c9bc413d827a16b227bc6950d2d0496092803b00ce03748be401180221922260c0110e01024600880908067004401944a7802219aa0a0c01102811266008872080270044009429580220a5224bc0111131042e008810a81870044061431f80220c7a22cc0112b9509ee008827a8887004476f43938022189a1c8c0110c3d0de6008861c86c70044b1f418b8022062a198c0110c350a8600882a08573004430a42a580221842121c0110c1908ee0088606840700442ff41f5802217da0f5c0112a2d07a600885d883cf00441984101802204020f2c0110b55074e00885a48233004424c40fd8022125a073c0110885038e008839281c300441c840df80220d8a06ec01109f903460088914813b004415c40238022090a00ec0110045005e030924a8023027407083610022079c04e81e501ce046411a86090c0225dc506401183ce02740f280e7023208d400880170c26007406e80d12b7a037c5068f6b1f523d0c79e80a108c603f47e784111faa1954785889b2342208c7a481950a71037e07083610139034607180d101c1007607180e1003a03461d685ce803b007407081e7013a079407381190c262534ade835b125a3f7200ec0e301a20384073809d0022079400e87c5076e0ec41da894d01be251c1ad959681c7038407180dd054a038c06e80d113621fe2071c1e503d2079c04e80e70232034430482350c021a1c394829903a6038c070894d128e0d8478b40e381c2079c04e81e501ce046411a86090c021a2c04d81f481c3038c07081d383ca039c0f594d881c303840f3809d03ca039c08c80d1046a183c304860101c60eb41d889e904061a1c345809b03a611641bc40e3943203840f3809d03ca039c08c82350c121804345809b06be2832070c1e7013a079407381190c26038c4ab80dd14ce08ec1d983af01c227a211dc0e301ce027411a801103d608ec52a81e7013a0794073811912ae0374533823b13d2184c070ca192b7a07bc0708f7a8477079c04e81e501ce0464253941a81c7255c073823b01c60eb44f340e381ba299c07381e7013a079408c8613143256f4070835f01c63e1a253c0d1013a08d43048601283108ee04e8011003a27a406f8957132a02cc4c540e781a2027411a86090c0200440f481e5003a130411d898928661cbc34590df0ace039c06f84f708b6129c29a8a2d14a23b5c770847b1db514d6068809d046a08ec3049433098207940f490df01ce173a27bc567098207940f48609013a08d4068823b2866437c07385cf0022007406f809d13d2255c4c1899481cf079404e86090c02130411a823b0d16026c2b381e901a250cc86f89890e5e004400e813101ce11660b38583064108ee260809d03ce07942b193590476026c22c91490b9d08ee29a809d03ca079c9ac819b0342069c26083650c42159c27b8f7304763ec22b3c02f098113de260836503ca02740f39359034e068400b8011046a0284385819b0a6a1884304861309ee49043be856689ef034404e86090c26079411d82151e6e0c8c27b877d0fda27344bc4621802e004404e823503ca079c9ac80a1133a034430481e90c2600747d990111ea21c2c1918215203e1df43f087ed139a18844bc4535813a07940f3856326b2066c0d081a709820d943bd809b0daa29fc33a90110ae215bc556853515491dee22c88ff0b9d1b5604e81e503ce4d6411a86090022005c30980a10daa3ecc8088f510e160c8c80f92410ef91c2e51785710ade28f429a8a368dab19c404e45cf915e11622b1c4c106ca158c04e81e703ca4d640cd92408acf02740f381e526b23ee47d981a70f1a3ec22b1ca29013a18240f3861314da1df43b584f7203e08ec7dc44f783ca3df2260c09d046a290a190c27d0b4e44fa0dfc1bf06030e040e741f586c2283209ac5010be103f604e81e703ca3dbc7d682371fa1038e04e81e71f6e08dc7ee40d1813a079c0f29571133e252c7dd8f7f046a1824300868b24b21044231844f1fe2406c8008f0b0caa226c8d0882303363d52057c0350269027607185d701fa02bc30080fd0c26) (ReplayFast.packedGroup 6 0xec00e40ab8a1a17240e681d1038a03f41c680aa82b71acc30a406782b6071c2a48513054e019a0acc159030e4fc49f981bf07120e0407a81c32692042a0acc5c902b205ac38081cd07ae0712033c067151e16cc8a493d7016219ac4f840678f6e019c9ec89668a27144c0e38161278229a2289c549038e056c0ed8513155220a44b34513830e4fc49f983890702144c9e081bf038625d406585a102861c02289c15d0a2515260e3815b00260a9c550451382a2079a206c6490d6627d21ebc0bf01f907263f387eb0df21ffa0c6d60b270d055e289818d02ae4b220e3c997002626bc0e381db1281071e0ad9301134d056e0ad81c707ae06144c88621039226f21ebc15b132e004c4d783db07ae10342a4912f126e55a492089bc881b056c3b790f31321071e0ad89970026056c0ed89ae82b7125443790d9112e20e40b081c70ba222bc4ac8961113213344b890f312a607244bd945b07a2056ca90840d129d22661ea83d90bbe123446e8899129122be2e8883907aa0f640ed8a53099e177c24688dd13d6226645b83b3277212120e3c161112e20e4009896b152a004c52f85c9038e1924359914913e919261ea83d90c9257f20e3c013016202dc0e383b313e907262ea83db07ae072244bc97500262acc0ed8a6890df435c9eb883387060e0406580bf106520e600985b30b6e2a52419d4e30e02072e15081ca90534f0489480bf27f6035a335c3d507b219aa3e2c1c50e0303d4078801c892b435c0e0838103e9019e00983d507ae435c0e093d707060e0406394e30542007492081cb00e6019c3fc90731d56125408e90928d2f03d49f74695a2b614440f34679a382079a310d1f11281187e8f8896a8c3705c492045e9842a0caa21dd24122524f04008912686ef186c1bd869483930f143ba86968027004c2f489970c3e29bc1bb8a59144629348a493c70b0243644f58a1b0392479453487f1098a29942b7843b12fa249445945e98c3e004c53785bd06ee288c2c091cf243a17a41278a690c42256230fc0130c3e0f148798a2a8c3f004c1bb8a5914461f14526461b8f520f6c1eb83d90baa1da4463443b87aa0f5c21d43778aea0dda306c5bf09f617aa1bbc3770b86004c306921d12b118561ea83d90b6e4c149c3460d849e004c5298377278e286c3808a650c2a29a42db860c8c2b004c1bb81b90c3518361d2867886ef093c0098a2307aa0f641bb860d0c3e265c5268a53099602d4242818727e24fcc45a88bd079a03ac43388291072281c30a957d023e0dc403d86090379187e009852f14dd183630680130c2b27dc532460d849e004c5118615149a2564529921d099217043068a688c2b004c4cb43778026265c2dc8a52802727cc30a83771066004c54f8a9907821f144fb8a8e8c2b18541bb88330026187c2e089f3153e26841e087c5151e15d490e886e8fc315d4127461f8e1a0ddc3fb871506ee20cc0098a9f07824e443e28a8e8c2b0ddc41980130c2a1c3430f8a9f07821f1454790d91411187e30a8a2300021c341bb824f0e2a11c43fb8525278118562e183770026185455f933b153d185641986150f6e004c51183c10b021f148f1861f09f62a3c90b833b27ae18ec48d461f86ee1fdc9c88aa68c2b06e444b861f157a18549e0461f86ee20cc27d861f0fe62b041e087e08c3f13ec30f489780262a6454d87f324290dde00989f3112e0ddc4df8a9a86ef225c4f98013115e27cc00988c913de225c0178a210e9a0e7c44c86ab06ed23268a48896915f122c54c4899912e27cc009835d278e288244bc9f3002626848f8886f83aa2582432d5490d09210e89384b926a120ce511801313e629ca3bdc0010b591dde0e0848387a207d2009c0130b021ddc3be877b23c613141ea83d9239e2af42db93c7144e235c49588b90906121435980b1229a27e23bdc58123ca004c3be877a90470fe423445e98fe21be490984f128ca17a48f3866527a91dde2c080130eee20cc55f87f3104617c2419c01314460f04411877d15021f149578aa6904713c427980130eee25c40ea90d913651f869578aa90f8b15bc34a4785a7e6061c28691828eef1604009877d157a47943bb81d5136644f450993b5229227e23bec58104491af62e086bc8ef726cc0ea877789e625c2380c5c326b91af63f985ec8c7f1d341ae85b70889122e3f89214825305c43b14013802604a4511848b1336132424c89bd227a261c372866f0e36242c87095732a5626449fb89a68c3b19bc88e957289331874893448ba1b2004a243d12927f64f0406280d782a20cc2009c48b025226dc009863f0b0e288c54284c901ae45244fe40d7a27a28541ea86ad090e518405b8ac123e225d2009c48b025226dc2e188b5117a4384432801313fa1ab41cd80d7038a44f407d8a150eee25d206bc9fd01624e2c89e8a148027170c1d9914d018a070c06b8499002628541e883c9158255cc522463f94462a1426483d507b2120c24286ad016245344fe448b8252288c1ea83d90d5216dc1cf93a70e0224ac45c848309161324058899b12ba170c51c412983aa04a43bd912723e218344ba861d8fde1af49e1412983aa288c0948a8b12f61324279920b0ec64c043068a4715562b042e0921d033e1dfc1ab876f209d04a60ea85b9036a288c1ed83d90f5204a44ae84c921e618344a989750c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdda204c0dd0a46035c68680d708122f9c0ea80c48813035c00a8c5901ba4f1c65d83a11a6e34348798ce5077a0d3c2048d3b0a6a223489e89c9191110269e38cbb21e633941a782c5077a449c92080eb02e214d4446886710ee0ca43b094970dbe48041bb4251aa6224da00ac0d71a1a031406e8015038707545f340dd81ae031469981db1a19035e89e8250802b170ca3a83b301ba070c00a80d684a319242c08649044a094432480c5081212440ea8be4892303144f9839f03aa2e6c5ed93a721e624bc5db880f08170d5c8d344098c9203146858251178a10244f98cfe88130eac05a90e309a212f4336866f0ce20f9467a8c030b0a027c2484251881619249e380c50fee452436a84090e2a0942205c649018a452436a93c721e6102c3bb82518e321e0c12896050b6e34a23c1c63f18a51c666318caf276a30c236ad3c718ee342c65086d5188a1d34138959b0162046c272824f244e14ac80546d5a78e170c6858ca119fe0e94871866f143a33d2324d13d0e32192406281d517c6321c8a48c57276a1b5238cc64903b60312204c3c10811102e1df840a8c2b18549334705838214e237fc219064d07063d8915b0a2227ec1e881c08de3480c48f46d5892a349a335c4cf0d52280a324c0c51a1231dc0eb8bc50cd631149da86488cd7031468481d722922f12324c49519fd189e4558be88c43171432f83d10f6211c437f89fb08861e041fa81852bbe4e12242c4af08d504f61b88102818f11c42df8001090a04f40e19227018e04148fa461591fa185230fc61f1079004e00995cc8433004c10c461f8026200230ac013110d184600988d48c0f004c47445f7802623422e6c01311cd168e4ef888c8acf0fcc29c456181d63cfa0afc3b302bd152628a915a8a4b1aa4aae45138dca0db635484d121f21c641b8836d21d11246275846e890b11c4292824e85bf24943d395fd234a163c16f440d84ee0f343d8889d0df61c141ca91230e8a0ce43c0440b877a31a2204c3bf19150f6e23b956a87b3529409c4377a27a3222192c2151f9909463a68a10818b031459b837716320e641ec8b57064a43cc5ad8b29069e1dac1288937127a21ec40788e1234e05c4a378b0886ef0f6c3d78b37018a4f1c569839d064a43cc5ad8b2907820d5c3b583d916ae094449b893d10f6203c29a91a715ee2c2488283cd05865262128d57306ed04061e68251039e05f408043f191b2440429a43db966e03141928b5b21e62ca43bf876b07b21fdc81843d9818a16f406283318b024d72174c0b927b9057e2e18e530386010c1e487830acd03165aa80c5166e07645699241224e057c5ac93c1002244a20afd0f3165244f458481d915a60e7c8a48af704e2057c58c834f234e4f5c3bb888f01622d2c42e86b327b903161bb8b5516b60f1c59b81d915a60f6c5ac85b3073e031457b827102be2c648798b29058a0d3c8d3844527ae058444780b110ba35fc174828482bf4ea479d80b1144a2d2a062c1d915a603141ec8b18818b556487f93a902be168406282a1039e0e240a1833087b7076486c8ad287b313f48798b2887af0ed414a43d58b96445423886d10b5a45bca7b437b8d921ebc88a847109ce45bc100431f8b960c7a1bbd13d16110826104930314010c9689e8b0921e62ca424c8b5906ae1604192852316ad0c961cf91a7111e24949d3824f1695071e13b94aa831314e428795bc80cf21dc43383bd00cd034e3f685f280cf0854192401380ce004c0ec81d701a62564537862700ce004c2da856d06ed034e8f880670026075c0ec8958813b171c04e87c88027004c0698ab914be019c0c485d515424c040e3418986f60d340098a5f01a62ae4033839d078206221bdc01314be034c55c8067073a0f041bd89d906c206260c4888d07a506260098a5f01a62ae41e090e126fe4d543b0876b1542062451f437b80260dec51f83d512d602640098a5f01a62ae40c283c927e206c436a8aa087ab004c52f81d500cd0dee0098a5f01a62ae41ab876b26fe24f4407801314be019c0698ab907820dce1ce83d2838f07544b541c58de2168a0e0c3f507ee129c34a82030de6525a069c01314be019c0ea861e80cf034c00989af14be071c5598067152a20e49eb914901621032033c1c70026034c4d7806703822a842b78a7b27b207144b5833b8ffe04ea0e3c01301a643644d741c181a6004c15389ae837f138ca6740d381a6019c2b8856d1336269c308850d2a250366286878708e244fc008918e818f031c06c801c82b7042c89441518c5e18b44f6414188161582069c0d300ce15a40a090d9242e0cec286802f23ee48620a0d0d90ada2aa2069c14103b6019c0ad90d727ae071c1c3849127b2034c2b581be8283019c0a8815b0b92435c1b98a53070e07040a043738c0e076c537415b8bba056c8a4837303b627aa0a8c067054e05421b9d14921ae4f5c4198948838f21bc4b041518ada05420e2c4f90bed06fe4ae83f121ae07049eb93cd0702031c2889293003905460df8a8f01a70544069896703b629620a8c5cd258a29640ed8967038205443e241bf8bba16cc1ea83d902b627c40df892b117207120dfc5dd02b627c42d983d507b206fc0e2c4850162172486d41bf8b66174c3d383db07b222d445c90e1110a0dcc1bd87bb0f121f620b5c40901c5052e05381ab0296) (ReplayFast.packedGroup 6 0x252e5bb8bf317fe0e74ab990dd08151a6e1e0869a85d30ba44a5435b869a0d541ad8ce9197a25361e495369297316c1cd894885d344f4414920b29a20ba2489c90d227a244c4a0c0991281244e86c951b122625269058ce906ae251e97c93011a61244ea8d920b05d2534c489835718761ab405c91610baa25169808ce085d3546c1e083d305d24be43ebd301190d0ba6447885d111a43841e086e52a561f5c4a1951d0d5a0ba24a1d30117c525063b180fb02fa060c06f8126927f1b94815493180ce0d54496c88d234d24861aa9368923733ac1aa8c24922b022c00e491386ae31aa486d1f10ffa482c9808ced0efe34d481841e5876a0792485c87711c1240e86c8bee91ff0e6c35693dd10ba223c1ae91a682a7054c0b1801c8c2713bc30948fd84f2201a47ccc4701722f1a47bc36117f1136e1a984da8327064c9aa47b58ec603ec3da92a925724a8a443c6b3110e4e1a474d557270d221ea46892a8ac3469c446886710ee221a1b8c3572ae624f4407893910da24dc43d876b234e0dc41b7957d0ac20ca2473c4b7292d14ae29585ea8d4f134435348d191a24e2a46ac88f0f912346a0e87c8852b0ec414a48c9aa7a06f2046c0f70119231e09485e8821b16dc3548513021a24320c8c93910da24dc43d8190897f176425f45378b7a14da45ec67500fa392a3a2c38b0e891f462ca888c8f470e8c44446a7a662161c486412d81f604b21e5c3b50fa253e4adb42f785ee56da196c3b50d9e18bc3e84309a0ee42942178eae85232dcc17987a2821f0a4408742b9a7fa2382159c76f1231081e3538b0683fb1d4c3ab82b883cb0a6415987d0831707f43d883ad111609e41e582cd29d6081c10281e50316525c184832c87b3197c1ec48b7a27a2e5245ac0f92b321cda459c6a9217d22be43b832a9157561c59e47d58ba60f9c3ea489d899a133c5864899842a3b42302c3c70f52393a2bbcb63270e2bea046c08d025d0bae17591e884370f1410d406786aa019a06cc57701b114962db8524824b049491546018762180218ec761063900ce30280328ac718b42b147b38f6627ea44bc5c31439096e1da825a910f0f444c64885878628c243fc41f237521d61da86c90fa120e635495fc906716d42d88b989013333c9c38c38900302e457847e786ae4de486e87c98736469a0c6c39f03191f1640791a68f3f037c09642458ba609123c3d1270ff900ce8f980328f070be485a4745a2b251ec14c471b84ba0a62202c65508091c6631694cc8d1f17f4347406980d201b49a3447383fa11ca2b8c26b0ae2098a36ac5f91eb9159689c91eb0ac91a9e26c84cf19091a9621c842d1d2919262e3887e8c8b0ef41df8b028c3b199432c846c8c13136450145718c661a1227ec277122512461f9846a880f0104956429d81d20f44aef40c983ce0a74064801c87b70da4a2843b38f6209dc43a434b899a2cd2193c1fd21bd0c2641282cd06950a7614e801c85e3081418742ef87820f1cadd42eb89aa133c68f429d861245d212dc6c9222d074e1c59293061106463b586a482af0d649a1413da6f21dac1a99318815704f405583b3020a074a055d475015503f60ab9559054a079c0c880fd06120f6a09ed13d0279086e3b591e126f104f6248813d03b6075c5ca81db0a5e075c5e693f71762061c9bc8939101a086c5e4857903b614bc0eb8bcd27ee2ec49bc893510e64fc41c5838127e6061c30e81ab036205141a68369174a13f41628bcb0d920a7414c804303da45f417782f084371364372871b0cde15e49a384071cd104f69f980eb27e20e2c1c081870a5e12449fb821b158e2b345658adb06ae4de42e9893d101e04f456b857915b64de449d88bb126e202c49a88730ba61dac5668357051a0c9c1b48ac909fa0e641628ad90d920a640f6825b0c120baa193c5d70362027c73485710bbe416c3cf919d0ff20bbe3a3958a827b1b9409e91a68437124413f85790a5e076459f93f716464de449b887b126a21cc41a85d30ed6255458281b5051a4fc41dd8187046a18740d581b1028a0d341b48b1307460b1444482eb037a0bbc19382750c5200c410d88090025187604a8555a7e20e240c394e3054912469f980eb0a5e2b0c9fb849103b6075c5e68bb1172a1dac9bc8359126e24e443d886d06fb4d0c1be85fe89234fdc9f980eb0a5e2b0c24881d9158e2b2c56d83610ed64de44ef8937111a21ec8d3836f2685124629793f301d64fc41dd93f716462c1459f876b26f20d6410a8937127221ec43694d688e7043c9a5830c81af035c06282dd21e600542e0938308e6287427285550efe18740ea8be517a2189c248461d8efe342c1bb8cf50923135c8064473a27a170424881d517ca2f6c5cd84d1093243cc50e8be9176e11cc5e84491a27a17046858cff18ee134424c90f3143a343c6648cf508e71b9430e419983320732204c7c10a710c861e6864481af03141908d0905ba035a190c0c503b6075c16e8bc4848711c439f824284fb48c413e83212aea11ca16ed0d900290a2642e8399077e09c416e95fa83e71a9c0f9828887ab02dc356828a81b7036c1ea43779a1e1dac66443399a721dac67141c397fa1dac61040dd86721d14acf40d783b607545f1401581ae343406b801518b20e6c06e80c5081234ec0e190f319ca0ef49e38cbb058a0d4c1e9888d1462)) (q (ReplayFast.packedGroup 6 0xd5434d416d87a207640ed8ac5051a0fac0fa8ad7121e1aac4908ac282d305b40b485f4827f1ec41e880e928be449c09f924085db0b141e195fb11810a0616283a1111e0a0443982ec85031e9c446888f1106249414042df85be223a163c351058d04fe15a813e86a30d44352830886a3109c21984351d310b4e757927308423a82163d5b31d590a8602583f884f73ad485982411f8d07960ca876283bb47c43fe417787321dac176887126fd00d60938034829b06d41d182c503ca24d207cc6c90b8e053443a875701f105362e3875310e903e613d823b2bb103de2e383ca81eb4fcc0b7870081ab0a842d081cf039a0e2407a87010722050a04ec0d50da2165201ac0f7013a53ec0bb809d006a1b0a078c21506b2033e3b195291f82067c7e44035806a02741d880cf199603dc0788d150ed60f143eb87a91a020b045e385b9074e06d447c81090fb224d441a81bd03ba20ec07c814d100903e6137827118f203e41e683df116a1c9c906414d905605141d882d705860b1c0a6875b29f251cc012830f06d248e2078c7ed01e100d604e80350d85054e1b4906881e30ec40e293cb0a5e0f6201ac0f70fda02741d880350fa2033c3ee835707361a6c9808d26819f0b3493d81850d2e0d940788153019d06a6282812e819f06a404c95a6813b027461980f7188e0e640bb81e318be033ca748bf113fe315a0f1c6c70d7105de623803518a9027686c817717560e9c07b8ca303c613fc04e8cc1019e53a425b92f91971078e6518035196105de86c80f72416571c0f18bc7199606d40bb843f1a2905de16283a10f520f143eb876b05a631e439b817102ee0ca2169c7d706a20d6c60241e3a416571c86c80f703c61b1c27f86b9019e0dac16994e90ab21cdc78b817117fe1ac461395c5183d15663bf95d30ab255847c481ef17fe1d9c5f94559874232446768bef184e09c416281b503de369c35d40cf89fe026490693c501e203d406780e70d8a0a84a7181ab03520e248e841e381ee1f7401a82c5087e1f443b381e329e21cdc4838d26887f1fb421f409d8d8e1fb40e28559013a0e0437a87e50cb21cc2362c5c70d890b4e8ff91c682ab0b4c0aa928883c7078c63c47dd999600d466d47d19a2a00d4697476787421f443e446c58d8e13fc14546b98fda0714a2f80e90cbe0272358cbf9058a2ffa2cac5cb0ecd13061d393aa894349a401986dc83230ec435c40f78322518c07d84e907021302079c0f301ee007406183f7094102062088080896f0d7447b428b81864a82144c39b11a10796439880504de0792142c769263254e201ad13d006905de43c887b100a24dc13787dd0dbe0f7a01ac1911b0200d4615920b02ed078e6158177a60231ac1ab8c9107364be46434035832236049058289051612dc01a8c3b073a0d5c97c8828806b064490582891b020a2c25b88391192216c2ca853f017209c41ce85b90ed61f24446888f10ee2214362883510ba078c16482c70dd21b9c0de93dd050a1ac401a86070b9a20bc41e81f913be05dc2f44595876202e42dc8d350b29231e1b48fde8b2b09c41ce87a9077e4be43e4888d0b2a21dc1b488c7183d23261ce95c725f24c0465c4839873a20e442dc35b29a120e697c8944896f12dc6c0828b10720e6ca6992f9128520e616095c707364be40ac8cb88517330462f82c117de02e41458cec8d770854402886910f20aac9a180eb27e634d2145c35704e20e6c3e4888f10ba1aec1454595836a22344478883106a217416188c88513482c0c88d810512317c61d834f058a0e64442892c86b70264ad04289a4160efc0c88d8104e216542dc80b9051233b41a783bf04e202e42dc839906b61f22383c0e703550d6e67682c5036a22344478883106a21740de8285028a07bc61380990e0e061c1ad47079a6a1dfc6eb459592060e641ae871f0f9222342ca894485b303c404c815303510a263d482d911aa0e740da8835051206f225bcb89058230ca1ecd12707a2517c07480ad07b110fe0e287af0a5e449ca2f80e90cbe12dca5185c708850c5e1cf834f05be4f7a0c8c1911a020c5c093c80701f603340498126862f34ac8f88d2f227a31541cd8c8304e21b948798cdb0d8a22342054191921a064418b8d111a261c1c9d3892321c21f5c87e8c7929e210fc684931119951c1e1d283ab0752328c5e392cb188d0c5e89e831686b715e40d54317921a1f4c0c887fb0e0e34f4646839f062e2504611835b128d0c5e69e85b7073e0f043d485fb2b4a316c71c95fd031a09c4491920b11064384674831726223d5c0c38d308e0f24341e081910e0e41444a0885b073e16dc354883926d2248c870920b12a60d54988894a90b72fb41ce920b2602246c675869b1a651c1e48687d303221fec3834829a602315a383d5a50bf6409a174c0f70039064648682e90e0e44f46028c790fae344437293750322482c66547d78baa4c04684470785d224344a088ed1a22311c35686e510522f1c47c83a72716216c8708867148203ac93d93f319961c1c68442e9921a244c17487d7268a2fac1ce89488faf44f43eb4807a8c61d8c1c5817d03060a8406f880692974c0460f47d78fae0d341ae94d106c225345fc47d785d24d141e0920b129625441ce83d3111a43844a9869b2ae61f5a4a9cc6b2a5625124a8cb9d1772253e37281912ae5) (ReplayFast.packedGroup 6 0x3bc0f4875d243503562eb852f064a035ca64856d01aa035c1e881d701bd035606b83d117922ec42b6912703ea03ac4878b710ce2035206fcb23167649040fa8171121e037c0b6432587a20b041d790f307b108be281802082db075c56f40df8ce21dbc1ac85e911021e8206ac76f06b20a7c9904021819e008416c80bf0bae037c5e68cd10b6a4c043b180cb27ea1dfc6878d070ada1dbc07887fd1a32430c266819f0bbe035446e8c4d10ba1302078ccd12602343c3b780fb09ea48340788c0881bf0b6405f85d70ba60f1c0b687fd28c64c043b180cb07120e041c6877f020605f40c187d9127622ec0b386c3293a08bc26285dd025a430c06f819f0616466c23b8302845f42c42ef84ef032315b47e2416d85b203eca31930109ea1d8c9068389070204b40be81830f3e040c3bf85d702ce180497b87f9033e42c42ee90c282071da41bb4021819e008207ac76f1661008601085b50bae05b43fe822f167e2cec37280f50156035c3b4856d0faa134c8798b330efe160c86140f5967e2cec1ee8935124a0f1c2eb8af101ea001c59a8b3d0206172c0c8416d804216d40dc85d7045e2cfc2e9816d0156035c3b4856d2a7224d449d89251176177c26290f30efe0c941b483db166646741e586cb167a4e041f6432596462b7ca948359042a3f047e68fc9034e063a0b6c22f167e0f1c2e987a9004216d40da85d715e20e9c138832501ae1da42b69539126a24ec492880511760b0c2ef84c521e61dfc1a2836929ea51cc0c087f9115600048618b3522b6145c0c5921b02d90d165918adf2a52568a192caf104e20f1c0b7818727e24fcc9fb82a507120e040758b230e824de456f939912710a7e43b886706b20df2117c1d7004105a61e4927b06ca08ba0adc7bf0e8e05a2010c02f159a2f342e9815b178616c4267802101560a7c5e24021899e16c42e98b8304e24ed45e58021176209142b68649178900861b2802082b700bc56685d702b602ac1e58bcd178a54e449d88bb0ed215b42e985d717961fe42d985df098a136426a8bc917820f6c8798b712a522ec43bf832482b72f3456685d71706056c5e585cb087e0e440c8415b88e20f1c2d9815b07522f2427394f501b2062c5e2816d26aa0fdc1a2893487eb047408a8ec524563c721c8c391179100861e382cd24f60084a2e80eb0ec2084c3ec90eb05550f7e4048cc687231a7c304429f8ada0f9ca9c41038d3e174c59d8af10dca09c49988103098a03ac250416d83ce4faa0adc6ab0c11054e27f818b02a5042e10a8fb081b3513400084e301b21bf2067c0cf021605b40ec886f1721054e07d9268821705b48f8810b019e05b40ec829f2602056c43785b1175e2eb40a98ba8853f032c0b641538ada1da42ca410b82a6033c085816c848315b43b487d482170764085415b90de2e9a085c10b01f64c04905876309ea05f40c1920d02b61e7c5b68baf17522e8c5bf839b0721042e07d930124161d8c27a817d030604b4906879f02162db49078baf17520e445d14153a3e205b207ac5d30dca1ab499140cf82da054c06581d9017e0b644198b9917260d5c8f880bf05b22e4c5d093790ed624dc40580f517361dfc2b682450f42131426684c7173e2e5c07d809b241a063c5b580cf04823b1207ac57901e908ee1d8855883171bdc23887b30476038c1fa94b082a705b48f8815282f7062c0bd41538bae02fc16c83df0ffa07640a98bbf06ae4c045f4877f0ada1dbc861886120d1054e1ef8153075a518c40380cb01aa1d8c1c4838b0126058c0668205033e2424187829f0a3614b43ad86be82a702fc16c83df03b2175c98087fd01961b0c0a943df85b202fc06581d907be2efc9808be90ede15b43bf8357118e2dec27a8215019d0f7e0ec80bf26020f7c0938b85170e2e042d895390ada1da41ab8245126e131443d80fb0ec648340b885e916d10f7e1cd87e7176e1da44ff83df16de02640c741538efe175c3fc8f450bea2e1c5c0876913fe0d5c0a98b688beb0efc3f38bb7176a064c5de42d987920b3493d8365030a54d434b82d88b2b1b9426687d48ac30e6cac245058b96090cac540d5875a518c40383892b5d032e98080fb0ec605f40c18504817f43fc9d480cb017e035207ac0f502c603d40c380930355141627486dd018649a430992b882db05b428281db160115663ad86c32b161ff2282c1db02da07640178ac68797172c368837b032105b60ed816d0796141421d848721e62c8457687e7162114160ec8ac8879705b40ed81d915922c7c24a90f3162e2c441ab818d22922bb20b6c1db02da0efc2eb82c1051a0f2c05580d70ba2531c0ec90f315ae2b2c2b683570ede14141e8924103ea05c406d8ad1099a177c46d88e510ee203c194836f0815036e3d780da8a0b1ff41efc77f20610f2e160828d077e0f2c0ec90f3158a2b5c565839b07be0d5c3f3840b01ae2b6c4468891112a17442b6876f224e219c40588bb0f4203ac90087130bbd0f2e160850303b243cc1e58ac4896f15b406b443f8b960ec4a7e83752b16063c121803b23f50f660e487ff0c160f620b6c02f02d90f7e29793f707972b6c3f38aca82db076c1e5839f03b243cc565816d01560f7c00a43eb8ff256aa1efc3570bae4be456d85030ffe15820b6c1d921e62b2c1cf83bf158a1f9c56d94c902d90f2e0ec8ad88723))) (q (q (ReplayFast.packedGroup 6 0x97e0c5812927ae02c486c80f115fe2d4c5b38b3f110e0f7a0c5c495025105ae3b4891903b6312a0a2c5d104be346a094c129028a05ac0c584cf03ae2e120c5c0f107b505ae0b581d7031605ac0a280f10252039413e80b9098e14fc2ee8e690b061da4879877f1dfd09f607890d0831703c4179416b825205140b584cf03b62f0a0b5c0f1025205140b582f115921c7c566416b95b6133c5f04145828a03c417985b501e20bb20a2c0f1025205ac17981db178615b42d8814482d72b6c1468acc827b43cc59141298522001c09481d709aa131407881db178211c43d9818b097605ac13e41298522174407882f1068a097c078800705220bc41a282f303ae076c19290f30ada0bc45d88129027a05c4180434583ae0d12148c0f105220f6e56280f103b22bc20b2c20302ca0fdcae892c085230bc4078800705e60f745668b13036a53cc8798b0505220f6a13ec58304f90f7607882f103b21c7c564438da27a2b1a176c56d02890a3614685d107820f8c9aa400781e20bc42eb83dd05da43642fd87fb000e0fb41c6843f03b6312221fc5fb071a10fc26790af03b61acc68b443f83b6340a1c6c4d9215e076c1c68c430d52312a1c6c4d9215e1ab41c643eda1ae0e040b090d90a1207d42c183f3012e07449e68539095e143cade8490871b136485781db0d563412003c2ed27ae02c486c83dd01e2001c1c68b4f15f62d8c59d8887227a2c321c6c0f121b2435c1cb85d1071a2bd457e90fd227a2baa1c6c0f121b21eb49eb80b121ae0e5c2e89161227a43cc00c8b05071a2c0a003c0f121b24f5c0588b6515fe2d9c00383dfa27a2c3a1eec49505d90f6e0ec90ce85db0bb407890f305f90bb6189853f01e21dfc2eb87fd20621da41794129868a04a417940f1a3e203c2170c3c3058a17441a9856d0ede0bb4194859922590b6eabc93b68437310cafd8c7481e34c04078821b05b6482c66442db90de4c0410d80f1241607645db421b81e2032c10d83db07ba44f490580190b6a331c2b683a3036a1ea41778c3918ce4d5405c8271126a201441a81bd05c20b6c14243dd87b603c4437920b17610f6e10d913d0e3e006210dc0f10436482c668421b83b203c4437920b177d03c6980886f01e2086c2e983db03b244f400c81b5188a0c2c63b43dba6160f6c5e2421b81e24c0410d8d0e87b70f6c5cd421b81e207641ef40f181e244f400c82c50ec605c41a995c482530d4c162821a81e304a4626812907da0c4c29f877f01960e9c89e8019058a518c1dd8c7f0ada03c41ee43ed90de2f32094c3ed0eea4c4449b887b227a006409488e087db076443782f1175e2e3c1ae876f227a2e843e48763111a0f9e0b8890a87bf21bc9808be887bb16d40da8d071a3202e435684cd09824e94431859b09110f6e0ec87e7170d0f661cc838c8463133c11843cb979a4c445d84145a1e605121c8c5df0f4a0ca2159c56d05650e361a7869a86fb1da43b78bbe86ef4dbc446413f87721ffc09f413dab161d1c09e43459592076c5d243259796076c56c42b386a60aca185c2710f450a463029540848b177c46e892511b643841ef8245091a0a42122c2451a3505162e8814505fb39640ec81db15950bce1798adb03b22cfa179c1d703b62f32128c25126210bc616b82d9a27a0062166caef165e064c59342cb8a22063a148c29119fd0ad602c88a727d90a466839311198d094e3b48c0084772dcc14882f304a60bf2117c41f2129081e33e8681004507a6311869111461ad20dfc5d109b20f9ca9540f38b8a11c4079418f8f624a2a0bdc0931229001e13886f1000d04de2fb8137059505b6138939681bf029c00e40cf89ce4e12010c89d040d006606780190042037c630414587ce4c4206fc12705b2319c61491f118fe4de449a8925028a31f49c380de828b0b6463380bf172a16d48f88c7f260231dc2b68245098a1dfc0b69379126a20d43b58c29074e175c1d8823b18ea02e426381bd18e603eca318763025a051404d920d0712063c97b819f218505b616c8c6723e231fc9bc8935124a30a405f8b950bae31ec3fe88d90d8631f206fc0cb18e90086067801918c22c140eb802f1729006600c91f1004100660108127004200640678ca9185a174c4378ba50b6a0e9c0658c9f01724c04650856d0ed254e449a893b106a22ec0de85df028a131407d920b241a32543bf8bf506d60abc22640218032033c58980df0032033c8a4802081bf006406780df1625055ea51949681df02d40598c2e81bf00640678c2d04e2037c64f893303ae329c86c8ba481bf125401040d588e206fa010c1d71749006601083d128c60062038d12707a202b415a90d5292d006600c83ad019e008429783d10bae035c117816721ae03bc06f8b23051a2cec2b6876f02ae042c06a8adf292201c20abcb3b02ce0f4459e81c90ffe182ca5180e9094e0b443d9875506162cd436991d11165037e0b380ef29920eb486b852f01ae0f442eb856d02ae042c0eb8bb116e2037c8e8954682171b0c0b383ad0215055e0b380ef075a53d41e881c90ffe528c0749127094e079c168875505e1042e1b4847281df0eb41b2817a81bf2ec40858b7081ab035c2e885df099a07d406d8b3480e308541e188db10ce21dca6a8156803300841e880cf0bae08bca7a80d5059a49ec1b280192a1e01c40f3945d0ffe) (ReplayFast.packedGroup 6 0x38487981bf21e603d429f877f206243643fb41bf8876490459781b982e205161bb80e28253001c86c8b5e81eb1da407a40db800e56c206ac0071671034e245871f16cd02ae3f983e88033001c09d8b38800f44f400c80d503b604a400380ab018a1c7c094800701aa076c0ec80d322922b6a06ad13d01aa075c09480070156031406d80190372034c17982db1609036e16c913d01aa075c0948b3d000e04a406a81d7160a036c0dc80d305e602ac06285d10b6a54e42b6893b1176177c26285c710ea1d1c142835f01f22b0a06dc0d301aa06e409482f303ae2cec37280d503ae04a459d80d303720bcc00380ab018a16d42eb87fd0482167c1a540d5a27a04a40df80db159a001c1188bc30d96051426a80d4828b06fc003820301b608c45e186cb172a034c5e681290f6e02ac00a85d1132616cc3868145003209a412885de8463080c3db80db02522b3400c8007015600542e885b3046106fe89e81290406036c5668bc901a62f343db8007015600542d98b950cd618240df8bc30d3e09462b580d581aa39a2101c0db1796001c146828b04a2036c084820304fa2f0a101c28b0212001c05580d70406036c2e980d30b62133c2ef88db21c243cc1e5428d8516042405584b684a3094406d8bca84a3036c5e4800704a20a3445b42518b6209445e1428d8516080c3728109000e02ac06b84d904810a2e06d81291599080e145810901a6080c179428b8252034c59f427d86f6018c8fa850484d30e941e388db11ba438449287db0fb21eec3de86e90dce1dc43a8861484a3034c2eb83e08407034c68d8487000d034e06982d882c32cbc22a8b2681b7452400340d3a3e2036c879852f2482035c0b880d303b607641ae8acb058a0ef43b7832910f6224407140d381b614bc06b856d0ba249040b88251000e43cc72c82c50ede0d4c2e380d30192396489e82030b6a075c59a8b3b160a13340b04203959a2f0c5ca84cf0b6205861e1839081b710ec12840c9a22a1d4c1da89dd07a21ec40b0915b01b61a5425380c9040601dc9a0418b89fe062a128c129000e02ac12880d7229204a4879826903b607641598aca84d30acc72c4251800e09a409481d904a109a60948b3d03ae09468a48324848b543462142438f5e171ca5b423f8b96018c121423386fa189a107c4e71ee1080610a8f5883fb1da43b78cd0838319b424841a981820ba20c8c77504a102a60f780a882071f4c081418b8b8a0a2a0c4c3bf0559060e1ae876682ff0e3c17b40dd92220372071c39901c505b61e1816c82d715a41a8416589e656320b0c5c50595055600c8c64828b09fc00340c1818223f20a0c3c30dfd03761c780dc827f15e43c24129824e001a08dc20f1ee103ce3e5902481e34dec80940e3877a5792070d0d9167902a61af94dc812f13a4079406389ce5602027c17f02a900ce0768033254d00861f786108013026c0d440078012001c1e887b101e20bc40108d812a421d8402782a70b92058416e90f3227a449c920929327ae07d411990d50ba2528c07f81712456011402391f901c214e428585a70ad247442a5844306c644bcaa495cf11be395413484c50151013e00383d1004254846c082f10772449c08383d127e20f443d8924121e605f409440218012001c1e880f105e2013c26284490b06008486c816127ae07d402380628043175c1788007027e038c078823f01ae0024078804f0892160c071810501fe039c003913d0ada3c9c6e480e51dba008400c924121e605c408d82fd03760b84562404f81e2175c1788009009e43641f687ff201d013e07885d705e2001c004816501c6013c3ff932b01d1013e07287b10bae171c11f80d7028212ac33c810501fe039c28484af07e6025c248804f036609740a24165801203c42eb8007227a00641e887b1224e160c8e8810501fe14247e980e7201e3c943ff82e706ba0d4c8058e59060611d40fe414587e614e4981804e828315b480140e3a24e001a054c4dd0bbd002624a80d90b8a001c1e887b105e2175c94681c1031e1ecc00c851100120ee40a081c901c61ffc0a280e9098a1c0c31091950f0202a40c2832f02c9038e3d88a1f09ce04a49c2877901c505161e881c90ffe03a4807870321a60a720a0c5c5031e0f442c191d10a2e14641c287ff1fc23cac173902e8013001c178800924820504a4b831f0b8a063c288928d07a21ec40c281830de604a407f87c301ce1c120a0c7b3038205048934009800e4a3407881e30b8a063c3d981c107a20b3c893858323a204140a0949728d649041e885d7030a527ca5191212a4a09ac00491ac828311c425884a70d9a0802094c60b05aa3992003c00701e2035c2bc850d030e050417893f301fe039c9fb81ab035a155404a836a800f175c29f812921b2435c9eb85c902c20e0c1c0838729c605140c48007227a43cc0f58019008a1fe43bf856d0ed23ccc0b582e31f4d001e0c48145031604a49eb90d9000e14fc2eb87f921e61dfc0c8876907e9064629f877f0bae1fe42e881db293a1da412290b109da06420c4c145031604a407890d70702436489e90f305b2073c177818902e20b3412fc2c5069e57120c4cb351156555c5914145825243640c5825f01e24f5c86b838329c60e1c1c081610b920bc489e81eb0032011c0a284c505d6160c031d3cd0312018a0a2c1db0289)) (q (ReplayFast.packedGroup 6 0xd648a580f9042a059c1d687b1224e0f4492080eb03ea47440b88205065621f443685ff04de0e5414b82f529850abe08584c721e607248a580f902ce0abcaa344c78606075417540eda54e4ae407644bb859a08541ee42cf859e1aa416c44b78706550a253c39f26d100d63d783b111161a64a7c4007800e00d2250c0071041114600384508277001c09d4495800e418a248c0072b49123600395d28917001cae34489800e5342243c00711c511de0038a3a88eb001c5954473800e2c2a226c007185511260038c8e8887001c5ae443f800e34f2206c00717d90fde0038a9087eb001c5a643ef800e15ca1f6c00709c10fa60038c6a87cf001c5dc43e3800e32621f0c00719b50f7e0038cd487bb001c66543db800e33aa1eac0071a410f2e0038be28773001c6844391800e34c21c7c0071a650e1e0038d1286ef001c6804363800e33da1afc0071a210d460038c328697001c6584345800e2c6a19dc00719450cc60038af8865f001c61d4327800e3152192c007188d0c7e0038c5a8613001c5f84303800e3012180c00717110bf60038bc685f3001c5f742f7800e2f4a179c00713550bc60038bdc85df001c5d542ed800e2b52175c00716ed0ba60038c1685c7001c57342e1800e137a16dc00716bd0b660038c8285ab001c5ce42d1800e321a167c00719190b360038c788597001c67442c7800e348a15dc0071a290ae60038d3e856b001c5b042b3800e3242156c0071a490a9e0038b42853b001c656428b800e3202142c007189d05de0bb8007197a16042de85eb027e035c0228bad194a075458e4177800e4cd465e4121814e0484aed414d800e344c145814d0aea34320a6c00702ee344c29f814d09e61ed4142428b800e4d9c68942858bde47c43fb4277800e282c689426d827e4aba0ebc70b248105de00389991a25053600382391a2503e60038c7903aa2e72007c177001e079c0fa838929c5003e8798007029a4524085819f0212571c007828d24820f44297817101ae516c0e487ed0ede0a4c07c94bb11ae09dc37d82bb1246084c45741c9800e2ee40ea8cca833f001c748414d8d96577207cd149001e0a34a2d852f07a249040ff80950016042ca64826304ce072437c819f0d06272c8a987290e5e0a6c25d80471cbd003e0ff8095001e05dc085914901f24fc40c3838107160a5c0218579029503e600387d32b8e07fc08480d72ac21dfc0eb87af0d920a6c02385c701f217cc43a84ed095612bc3978303047605340ea8bd282ef042c8a493f324f6449c0bb838b03a1072e036840e82ef001c08480d7051a1754ae3877f01b6075c36483b5053207b42e388750e8e05340ea8bb902ee2eaa0a6c0070f52332c5e38ca3078a0534988410b800e4524084828b02160a34228811904da49ec3bf956103960c9c36481d683970e2c13c81ca84db0a1408cc3ad06d209b44bf87410cf60b4408c4285850a0e2c0fa410ba2920a2c1d683690212449c92090f302fa042c20694c9113e074c142410b800e04ec08587fe8527001c6964291800e1f3a146c00705250a2e00383ad27e20e243a0838b229204249f9852f08a20a1619394ed221d0a068c88269896a4ba2128c5c328f90906ae193c9141503868f88007266a00d407042398a0e282a118cfdd0f2240b210dc2030f060be482e87912195080e3a388f105f242dc3cb905e83d7001c6238d131a024ed463c41db808a0a9c16e416b858e05ac0ed8309085641f20edc437272907660038c47106e328a0ccc007067504d62c2813482bb0ef41d283d3088a163c1404045a27a011205ec7ff003102ae15c80e2808b02ac0cc804521b2170c4af4045a1e6170c9e387b10876490489383d10a4653248a4817d03d6125444b802502ba17ec05e8843244e3ed47fc922b008e011432a8e7f1fd63ddc11c8144837f555c3dd415b800e3cec6808c4704e2056a0ccc0ab033200bc0aa4199805e001c0cc80ab1636452461993b5092a32c20ccc53f015643cc0cc877f01b606fc16081d78ff240c20dfc00721b232fa0ccc007015610ec0178cbe81a7001c68982c1194502ae05580d30332170c3db895e833343cc3db82d7224e0f44a6485232292125444b81f502ba489c9158045008e16040d9853906d6447c133414588320ad2069c00701a631e487994a70156125431f8c828253001c66d93b51875034e05587b70a7e034c070c7f921e61dfc06d903081a7034c0558007248205c416b90f32b8e0f441df83a50f6e469c4468877092a07243b088e10c7e336a069c0ab01a6001c68a9149078e311c0c980e081a7001c05582d721e6490466581712b8e0f0c162876f065221e449287a711ae163c2db9149092a086a055d0f3015643646378c7d0ede0e641a783bd0e3e0f4c649888d07ce4902055c0d30b860cc406980ab21b21fdcae140ab81a6148c05580d30252125492091270e1605f40b8843b21e6079c0ae9227016205146778c3f11fe337a094d241224e1c2c0758171087643cc6678c4b07860b141a9876f074209c4194887910fa217443692010dbe03a43f88d1707aa1ddc68240e1892a3402069c00701a6038486c871f1a810386003839905ae43cc21d924119d6571c0b8876f11c221ec44891a681a7001c86c8d12810b104404240ab8252170c07081bf01a60edc9e080ab26ae1af48f78198837f) (q (ReplayFast.packedGroup 6 0x75417581ef074202dcac2823e8153217c42b810903b60c040ea847904fe039405b810903b60bac0f7827f01520bdc2c182091d9d0c0623c827f0212076c07280b706060c041048f811cce160c45e83628603042413f847903b603940ec80b71d9d0bd608481da81730bd41fa80b905d90bd605b80b305e10b7e27980068097012c41142d38c9e49c2122c16f048a02cc5e1404b88d2012c38e42b18b7a457214ec29d059a0f1c15d429d87820efc159426d853a1d34163423fa27a0b520b7c0b5016e01c20a9c15305e1041689e8472806b15e4136803481fb2f645cb837117a900d69f980ff020a039c9f8838927ee4fcc07e8035030e06b49d9836b012a079a07ec10501fe061c3834035806a061c9f98393035500d69f9816f0a5e4c04a78818701d604140f3809500764ea49fb8565006a0b3406a82fd07ba0c0c22880fd042a0c940598ed0806b4fc41dd93f726020b5c00c94f1047e114426380fd01f2075414681c9006a1dac2d187c8847f006423982ed05c611d4250839d0b460f4a0c1c0d508e611d415a833103060d1210cc37b047d07ce1bb82d9298a0f8207ec0fd0295053e98886e522390296157826505a614bc06b804505fa43cc1ee924102e2449c07583d125260a8c493814f0dbe1b84a4b876103ea0094052833b121e0c0c0b6886b10f600642f440a58786035405982c5014a21e400c8328814b0b141e18271074e06d441a885d2bf607cc2cd858d0f5636a405281bd028e08620a7c2d321e60f741e1827104ca035429780d7008a0bf405983a7248205c489380eb056221a442e891f27160e1c34f94f90ede053c19d42d384ca03543868450855f44f416642658196099214fc3bf04e20b7c3e44265824e001c38684910bf6001c132429785161074759428b84de08bc219841b1d4908be21b8435045d09be16992730872108c84742538b4217aa128cf2103763b4a121c5c10659070e0e1876f04a5081681c904d08fa3bba0fec63b0b9d061668181fd02b6076c0c241fda60234a40708d0302b601140c2c1d517bd058e003843e82b7110c0ad8b6302c647940c280c5030e090a0c2cb3b03fa08140c292f916c9081659d839d07322b5c017817683fb0d5c8798b2c830b058c221815b239e2d8a0b1c5810885056e0ad95c30885056e59d815b165a0ef41ab839f0f6e1fdc3d883d1248205c40b18b4f224e06140bb852f018a1dbc221817d02ce16041e9802f15ae16dc59d83bd0f6e22344478877124a0ca4a91941f0aee0b0c3a3869f075a0e5429c8fdb03a506165a785b702e22cec22188d7124616f443b936d11c203143b0850d11ce47120b1c9f30885056e3db87f7030a4902094c5c10d41040e1d78e5304a2449c008924081a74c0407040bf820607f46874089a66a0222056c5f10e4217aa044c089227a0a2a044c007058e482c1ef83c301120bdc1b180ad050a09c43558317017e0a72056c08920a20bda044c007058e0eac0da920b07be0f0c3d38363024e0a1413883f111b2248c43389c911060ab418a9503224d01c6044803500e22e3c18090f3170202b4a788b7d01a62e340948b8b0c1a2e142db84da825302b45c190f3170253c45be8071171e04561e2837081a702b45c194f116fa01c45c7830121e62e041e280890d7a0dc45c540ad970e00d40388b8f0e3e2e0a044c3010112179c5054089ab860c0201ad13d006a034c5c6403596fa02240388b8f17060f045bf83010f5e0ec43f98b8b06e22e041e4888b006a02b40e840d3811201c418087b70efa1fda044c30101124cb4562408996fe0c0408a80d3171a17041d887cd226a1d645c58071171e0c0438a913d0bde022449f8b7c81a704545c58071171e0c0438a913d01a62e1208ad3930601034e0868b7c80e32e0c180807109322e32038c30121e62e041ab83bd073e1604ae187f117160f4c180888f124a11545c291e509ca0c02026c5bf27090066879804d069a122c06983dd06b20c0c1ee8019251a5324487848280330354920817d0216006424b816301aa49040be810b0032125c04a81b30ad2045200cc0d50a5e00641dc804505fa0ddc2dc80e5064a02cc1d383d10f620b340f5807107860ec43f6839506be0b0c35684d11ad2167200cc3d12a0a006208ac0d50a5e0ee402282fd06ee042c0728325074e06d43b7912701d649040b883d10f6244f416681eb00e20f0c13893b507620e5416181150dbe48041bf886b0b261664ac8411587a252941bb832501aa03a4a4b848702720d7c02486ad0669013602690f301a71224245835708ea072408582c1008a3cec1ed82dd025253c41f4404d809a0c0c1ac90f307b9013606a834d21e6122c16b810b227a0b34026815b01a5013606a810b05760f74192876b08a20bf4059826f0ff207ac02684e7052e3c14858811d022a3b141028f1c852f51343bf426f81aa042c19282fd016611441d8827d01ca09bc0b793f327e2079c1c4874084df0aec1ee876b0efe3b92102c09523f5052e09390f32296042c07c81c9098e0abc0a582050ede1dac06b852f0519081610a90f3229608140e6939b03363c340888e6e840b0854879914b275a3ee20a5d0f30392042c2638359229603e40b383ad0ec209bc3bf816f27e6061c9f881e701d60e241c58205053e0c3c48b8747052e4cf40a5426f855e43cc0e4810b098e) (ReplayFast.packedGroup 6 0x41c2898c728233170c1e885ef2be61fa207bc11923e203dc879809106ae0ef408c81db01ba0e740ea8499168e16ec50595c309ca1fc45a0815b0d524da208cc03521e6024408280dd03aa034c5a48357073a078a07bc119000e482c04880f723e20ab207bc0d301ee046615381d503b6037207bc0d307821f4c08280dd220e07545a385bb2b86160450587f7049e04fc3968b4101ee035c57095c1037e064c58a87472a662bca082c0d303b503f69ae8cf881ef03dc1ea824101ad03de1b080f7058e0e7c97c40f7a1e6090402280dd01ee02441aa81c081ef07545a3408999f2022459940ef959205bc5d340e181de50b206ec2f701c22f5c2e08bc121e602441ab80f70bda03741e891d11fc1037617b90f3012203845eb85c101ee4c245e8876f0bda15a45e08357077a2f642ea80dd273e0e5c76340f785ee03845eb8bc121e602441ab83bd0fde1fcc5ec80fd29e20f345e881cf0d3605c41b795c481c32f0401a8bd105ee43cc04883bd0f6e441c0708bd90a462f541ab83d3111e1604492824f08aa2f3a070d0f301221edc883835701bb43cc34d809181ba0384048824107bd03868f8809081bb02441ef80890d3a335a048ccc5164a07540ed8bb280eb01d40488333227a453a048c0910cd2199c3318f8281230244199913d2271024640e8333042605c41a680e1033611b407b8105103a066c23680e114160ccca64870d07aa0ccc1ef8171069a084c3b7832b01120a9c43d889103320d8c1de853507a60a141cb809101ba13f2082c105066601d408c95952ac504660828333032e0464a648227079e056415b81d082b3032c8bc91570f021d0c29b4119820a20740cd846d01c20ccc0cb821302e20d3408c86fb279e1cd439983d507be018c3f6869f0ede0d8c1958879124a57f4a0f91a50b5e0bdca3e826c8233041419994c8820b20740cd846d01c20ccc1098171069a03de8f283d507be064415640e1903a066c11740d581c247c406a40a98b7602a416a40e18566038416a91131246438414e9355006a0b42070c0d505661d341d2920b07d2056405481bf05a1035623981db01f102a62db93d905b10246742811d2019019e1678448801b43cc07b83d101c20bb40fa800d00c6056c89380eb248205c423a80d5073a00640338331227a11cc0c6893107ea0b8c0c1957e80cf44f429780c5224e03ac920817108ea03542398067111a07ca033c87700ce4db417181190689003623a852f018a1dbc920817101aa0ef400c870d001a517c05487fe801b1c3423a852f018a1dbc920817d224e03541de8019020a0b6c3ff83f101d20cc432f84b903ce1e04006873d01220c441a2410588ea14bc062876f248205c406a83bd015307cc446887726da02a419440e1833e43cc07082e308ea006406a82ed03e6223429780c50ede449c07589df020907ce06a8475077a0dca0cfd0f301ef035423a83bd05da0e7400c82b50942088a070d0f308ea035407082b509420a5c9bf893d06d2203c071834481c343cc23a80d50a5e49041b480c502e20d149b6887b11220da41a2847501c6035205cc17128dd02a6a84834480c7032c05c80e100c6067c0549149098e018c06580b901c2067c1088495021202a48a486c901ee0a6c12d820b1f3e08b41b58fd91f9e12040f940f7892a1b241da878f01ee157c14c822b04f2576c1b5896c81ef1b2414780f684170dac76a40a98422042405481db04fa039414580cf08be3e04733820b1cd502a6108830901520ba213ec34b01520d42067c0cf06490846160814b05820424072828b0422035c89e8219898e072407c82151da214f49dd939b1db23b942a38ecc8423131c0e494f127e603e49d68898833f032c05c80e10212076c13e406381c202e4065819f29e6018a067c1d500e1018e17a86c70b9604241bd803509ce11c41ba80cf0432018cac793eb2aea011cab692b922720844a00428b82120a420cfc0e1017204240658d81006a035c022828d0392003c3ba80e5059605bc0cf83690515067e084803501ae011400782cb02de44f407c80e50392360414687750baa067c3bf8d750e3e0bf418583248517006414542cb86ee0ae60ea82f085171dfc77840e181720424070418389f2027cae440e18526011414540b981720b6c0709301071d038605c82db0a7e038205cc00708ea032c06a83bd003202e43f682b50942060c176839d04470a5c877937e8307001c0ed40b9800e076c0658223000e0354176839d003211d406586c3068a0b1405c82b503060f349f881e3a5f2035a05cc00706620354176839d036a0ef4a8081e30d7211cc07280b90d3e35a49d242978baa0a1a148c16f01720c9a145c035071d0a1e01a80c483e300d406b41c1873e1a6a065c0cb02120702065c15b23e200d41c880cb008a0a440ad4163875207c435782868197058c15c8035072243cc1658127063e23a40658184838307040ad41c7a48211420e0c1db052102462dd874d22261a2449485690ade202c153879d0122070205bc0bd0b5e0e1c06a85c905fa00d41dc90f307ba00643b785c5016e003c0e3874d02960cea0e3c30307ba0eac0df90f70576248c920887702e217a40e382cc84df0984346422f84de0a2c11782971d4508262fe849e83df1c8c3fa41eb8b82001a05bd13d03d502a608481db033e02a408481db0602))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac04981cd011606840d3819b00d6073c1c08389248200fc521830f0b7a570c3ad87728117022ca734093839e0e240e6809302461c0412981428117073c1c485db26920a92035d0f300d60034093913d00d6003404d827703360d3403d808b07ba0c9416684bb02fa092c42a88671f3605b2045c19b04ee01ac006809b01160dac1a6807b050a02a409b80c28153001c2268449073602a4253814f25b61a7c35980cb03160b6209bc007042a0a14a9687ff0e1a018c1cf83d3112621640be824a81870b5c003847707b60cbc1f487a7073e09c40be83d3031a2234447889307c200bc96d885d124a21641f380c302c643dca0f824d049606d43a482830d46085c44181371d9901ae13b819b00f6042413c827d051644f403582cd09760a340ec8f8104010a360a492410ff254b2145c10904f20dac0848149017a052e8a4814a84fb0f7413cc00d04fa09e40e44285a482123213ec2f5001909e6006819b24820a3413c83d903e109e6006828d03aa0d34177814905260e7c97c81f084ef066c1b58763001a00bc26340838822020a13ac4110ced09ce20883ee84db10441f642698822100a043c411010d096e2088400848310441fe423b88220ffa044c42f011108e63398088845f10c4044422d885a022203ec07d0111089e26580888447135c044421388560222108c4290111082e21a808883fb15bc04441f3884a02220f7c423011107ae210808883cf107c04441e5883a02220f1c41b0111075e20c80888383105c04441a9882a02220cfc4130111064e21c8088832310dc044417f886602220bec675011105ee337808882eb1f7c0f740fb8b8e03ea0a2c4610289017602e82d2829b053459e4129825205220b9d33504c905ae14a8148828f051cab6416580ba0b4c42689050552193c34886ee82bf18c41504159884e02220aac53925a606ca0a7c6ab26d1035606a8154825b04ec00640fd8ffa1fe438680fc80a301442a185411ea5033e230826e816b3d2c02885451ffd02c601780cf016a04240588293276a0b2a077c65b04d2103a070c0e101dd03ee3a99492819b05ac2378088806700cc06682df025903b626480888183118c137409d88fe4d82019c0fb029e001c1da80330b9e030416f81eb0bd604bc50e9339013a05ec04c819d02fe03b40a1414f800e07ac1da80330b9e0b7c295409d8116475a019c00705be07ac2f781590352053c00393570d9e027416f81eb0f5e1fbc3e0853b0b4e00ca0acc14f013a07ac0ac87c10a2214ea0acd33f000d053e00381e502c900ce1bc8032813b0ed4003809d029e0b7c36c414fa55a07f41fc4149800e02c20a3c1eb0b8202c20a2c2610c79050603684a90562103a08cc2e125ae4b9a083c0f5018903f63db806281b7036c1f540f988da08bc04440f781b656aa06ec2051dd211ec77540c784760222058d0f30162003416080b5a27a03e2058c0350f6e018c160800d03920a8c38680d7003211443b794c90162528c151800d0e1a1144a64813b27d2072405a84c72a96468a05ac2a3001a1c3422894c902764fa448781f48163231c00695a3098d00360ed800c81231aac14f408981ee0d8c04489f319e5022607b80c719fa02c41b181070fe233e42978cf521e602443b780dd011249040b8912701d60f4407e8cfb0756183c26886a9016a248c49584bd227a07d446288271172203463980250a4a4d341b685910b2e1b8c08f81450a99041e07b8363018e33f489380e905fe03dc1b181070e2a33ca083c0f7018e33f4a2f92410aae03a436f8363224e03ac07e8cfb020e17bc89d87b528b631cc599836d19f1041e07b80c70db633f207ec0f706c6031c24c8cfc818f03dc1b18107049e03dc0638b33016203740a38c41016603f464e811929f21a7c0a08cf902fa33ca0a3c0f701fa327408c94f90d3e050467c80c7166602c4a838cf328aa05f208cc0f7028233e4083836319f6093c08c414181ee0d8c27880f706c64794083c0f70b020d8a07ec0f70162031c1b185810b7a17ac09f8cf521e60244988893710f624d441a87a901ba0e8c0da83c5058a20143ba82d701fa2ccc1278a490e9e1d2c67994552b8a16e489e8173037a31cc0a4827504e6050207ec0f706c616f40638b33149602c406e81b501fa33ec2c085eb21e61af412784c5027e024467c8cf328aa33d498885b9227a175449a8c73106a2174439894f2662053c260869f29f2327452483a3058a22240de938d2b8a09cc0a4814711de05d430f40fd81fa03dc1b181070fc233d2083c0b101ba16ec1d581bf020d03f607b8363023203f42ba81590baa33d208cc0f70162031c599945519e61edc08c817c81fb03dc1b185bd01f9056605880dd21ee248c870930f020f43cc04840c781ee04241b18239011102c607b8363018e03dc058810719e633e42918cfd09e244f49c1827718e616dc4378b33276a31040af809109b600bc64e40b18162041e07b8362816303dc67980b1020e33ea086c50d0d7d041e07b815901ee1c34044810d276a33f462081d7224d02c61db8e53016203dc08387ef19fa33cc0c8870d064231cc3538088832303dc67986ad2292310208cc0f719e61aa467d4107a73a03dc50b8119020e0e0472980b119e633f467d8b330d5205f63538159a27a31ca083d39d142e046407b8cf319fa33ec59981d101d6) (ReplayFast.packedGroup 6 0x495c19b91691e3e1c343bf8f7b005204d408e800d00c6020400481311026029c03780471056007409994248107000c7b981971e6e150c02d401780423db40018f73002e3cdc2a180831ef6021c22987931ee9021e02c8f71023a08ec8dc8086810700847b68531000657ac00bc0211eda005c2298082802f000c7b98f71002e065c7b5811d010e025c3cb8f7a802f3dc4035805900063dcc78f8029010a204440b8849119a030400b82730a7e1dfc7bf87df1ef2047443f40c180b23c7c0148085102246840018f731e6e150c11d409780d6000c03d861d00423db406888112342212402c80170c1614fc11d401786260cfc00b408380b23dd4323825b1eea000c7b9805b0a863cdc03580591162206c0418f6b032e3c7c01488bf010a3d6411a866725e1020e7ba80030f323dca02dc05900063dcc02d823a80f30fec0018f7304e6232c8d082690c8e193432a8f751ef23d6422980f924f901ae001806b1ee5008600183fb00f60f94235802d00b23dcc010889b114222948d088cd10360cf40428f7d046a196403c868722d63dec13987970a7e150c7b594a3066e3cda03cc00307f601ec1f2846b1ee6468419e8f7d0cb208d423380590e4a1cac7bc8f770c9a188c34882690a7e150c79b91511eb2078411e820d1ed61ce48b3402180060fec03d83e508d63dcc9278f7b08ce008411a81d900063dcc93c806b9efa150419e805b915a00de46682728043000c7b9924f1ef600b402c80851022468419e8f7d1efe096c11d864d0a7e4b8a00bd1771eb1000e2c180211cae069c0018f75002e3db40e08f6f06923da200bc0211cae069c7b58003002e3dd2010c0031eea07cc11781911ede3db47b8821f0a2a12a48b240178a4e1e547bd40038b02008472b84630006005c01b8509009f0264346403783b2000a00bc00309ce008472b80171ed6118c34680990031000e0108e570006005e060826100d5000e0108e5708c6005c7b78f71033e3db493a8f590a4e3dec2948f1f25a63dac18682e7033a15e479b800306320f8c02780970031008601b80211ee2005c7b7845d03ae3db496e8ecf0a523c7c31881bb022e0034003805b07f2149c8fe8f7b081a1d3417784f524361a3202dc0071d9e3c7c0dd849309fe4b147bb829b019610343558070806f00847b885e71efd008600b8f6f03ce161408e8f7f002e3dbc0f38021046a115c7b6802d00b2020c43f800d10223de400391a102ea3df4328825a8043005c7b781e70b0a005c7b781e708ae3db401684c500b201ec08e800d025e008404088031021008632686551ef220947ac4017889600dc72b80211ee2084c00b925b1ed9008603c84f10041005e11a92231e6e112c0108037019e095c7ac81111efa005c427921f0646194c72b821300b63db478485290bb205e478f411180f200dc72b80210896087c8b8800b09e23dc41098f6d0a92489203cc0371cae196c22581111efa45c42a9868d224223ac0398079046a18b41048f6d1e123d647bb87d3042605947b884ad1ef10446225868d006e395c01092231e6e196c2258235019e095c4758f591eda084c0168f71095e3c240889108819f098c2bd9190806f00842bd92348043196c911844b043e033c10180211e1200dc91a944f0a9e046410092a9044a128a08cc03704063df432d844b258e09bc7bd878b1ed500de0108f09019e3dc49118f370896395c10b8213022611e47b6852924a6496c78f870d046a0462010c0cf1ee2112c10f807301de008472b82130a423db2010c44b0bb2087ca26821f289e3db41018f7d089612e47bc864b019e3dc432d823724521a2c0d18f7b0c2e18b478f873b1eee00dc348847b07ee008211bc2031efa112c25c8f790c96176429f92231e6e08d413082591ed63d6491081a31e3d08967bc8f7d1e6e03ac934821704c2096418e83471eb20af415483e8842f03ac7b88e570426044c7b6800d244a011c0954203819e3dc49118f370cb6112c1a491711cae002c03982131e123db408985292502494c9128f1f046a1c3423c811884031c8c7bf405ba4463cdc02d844b046a0884428881904c2395c089821325ce3db42948f1e819f033c0ecc72f1efd033e32d94091eee12bc78492231e6e112c346823503b213a400684ad1ef208040678259246a3dac7ac853f0346268a100c1111cad07662848007039f049c24841bf832602247ba815f1ed904fe0e781d50b760e7c0c5816d21e616f406981670b022c9c1de8357027e4904893852f28a605c407580d7037e06045718931160e111408087470acd06fe8798b270ede06141ab81fd02f644f43d08b070f8a247209fd0f30f6e034c5938a0b0b02570c0b38b530fee1cbc280872d027e035c3bf81bf0e8e080c17d8fbc839f034c0e741d3a8ce518a0e7c1cf03b643cc5da41cf86ae0ef40b683ad073e00bc01a80d70ede53d40e787b12482449c1e8817101d60f4c446887706520b0c1d983951732074c498874116e9073e1ab839f25f22f820c5c16d03164524178418b83aa05f6069800c82db05b457a81d505ea01c20b6d335064d03e612a825701f1058e06c83ca829f094411b8f2c828703b40bd90a4826f18c47d1406b80d6069c11241358fe204d2091cf951f2606a47c740c3a03e40640f58ffe81533fa47fb81a92021024e7f381eb1fc5022e0d081a70336)) (q (ReplayFast.packedGroup 6 0x13a4033401da8e204dca344017802e082c0ac8e74802f39e40448fe48013045c03f40058006077c0028009046a098412b801d004200a40f780891ffe005c7d68fe30c5e194c96e92f520023b647fd872f258e180c01b8ff9049218940fb86910cc220f43b285cc805300747318e771d0a16943c48e751d0e3a0c31892dd25ea1cbc9638e491d02180c0148e7f006f124c94740298caa01940ef862503ee1a4441e8849041a1d941104021803a07f400185630042398c73b8e7f00ca19540d48e7525ba392426181f6804319640f780891fc648443979000803b007473c81ef1fe500760f1820b1ced00260458009041607bc7f9863d2001002673b81e30011005e7fe87891ffd0016002925b0116005c10580891fca18f47f840179cea0564004ce790c7a3a1a002c65b000608d41308257000a398c0048e7502b200e43158e79095e393400b86850c5a18bc73f8e83002612b4740401383be193c02e86911096214c0098f64802f09843978e868013353492986310e1a005c24e8047093639fc1fc801d1c9a002474081371d0d005e00b8e7924a6392401084b91d02210473f87291d0d00867248e4d1d9204ac051800d23923a0409b918a802f494c96e84af25ea1cac7248e4d1d0239fc0fb90f100b9001612b82350416022400280171f563ebc3979252802f08d412b80050112082c00b8fe50cb61cbc9638fed0f123fbc32d872f0d0a17f496380011cbe0d9c3c0923f08d215f200bc001000600ac32d81df24a618c409b870d0e5e1ca480490070c9e1a443128017008e126c1fc8479003a3c3c02e884b11f620fc30386b503f21ce43db874905ae1d7c805401da896176200bc003200e189480486910c9e077c76d811b03ee198441e83131202173439c87650dd6499480640058112082c0018ff1201e3eec92992dd095e4bd43958ee7000a3c52004c69100ba193c15486ec800b009c4098811107e21240fb805d2045000e0018f73002e395c0028193041607bc0448f751ee23dbc7b6865b03b24842002c005002e395c001805300aa015c02c8f091e6e3d647b780091ed612bc03a4009802e395c02b8f5900b23dbc33480551e6e000c7b987970f223dec8bf8f7c800b005c72b800500123dba002c01d1eea005c72b84411eda00b42238f71000a000c7b98273119e206c08e8080803b005c0018f730cda1e643c68f6b1efa008400e8021002e395c014843d192e3db2014c0031ee61e4c7bd866d000a005c72b80cd0a623c7c0148085006e205a010c0031ee61e4c7bd87991ed619b47bf8005002e3dbc03c846a803b08d40104017803a016c22d8f750006005c7b9405b80063dcc00e805b089e01dc7ba405b9ede000c00e804f08ca016c0028241115a23341398f7280b7000c7b986510c9a19547be8f791eb209649288f6b0f2e3dec93e8f7e809f000c7b9801d08c23dd400bcf35002e00760018f73003a3dbc0f58f7503523db496981e31ee2139c0018f73003a3dbc0f18f7103d63dd47bf804f028a3daa027c0031ee600747b781eb1eea06a47b6863122421e447be401d803a3dc4254804f043e000c7b984e500b63db41168f75056248d202dc04100b5013e00e8f71095a000c7b98061095e01ac7ba804f27d63dfc96381451ef61e5c7b5404f80d63dd400e8f7100f613d4027407b80d63dd400e8f7103b21422035c0031ee6087c1168f6d10622b92030c0031ee6196c3328f750f1a3df202dc3f90bf2050200ec0031ee6087c0ac817f1eda513c7ba4017813e022a002c00500063dcc0fe801700b6113c7b785431e6e026c0cd80191ed5005e0018f7303fa14fc030801d1e6e150c7b7844f088e395c03580171ed61e5c7bd92850686059c4e5401d8006007472b846123c901860018f7303fa3df42a08f6f088e479202dc0051cae000c7b981fd00123dbc22084471eda3dc4016805b1efa4b543c88f371ed63dfc03a8f59023a015c040800d102a001c461826d0e1a1ffa02dc0031ee607f40028e570a7e00740358017036100160018f7303fa3dd43c680051ef900868989358800b000c7b980211e6e150c7b786651eea14fc3c98f7f0f323dec96c8f6b22ae4a7c7bc831306ce0d947ac86430116001403093591eee088430c870f109223cc13a40219eea016c0018f73004219947b780091cae01de04f808b1e69016e0018f730aba07ac7b740218a7e3dd40018f730f261e647bd91691ed5005e0048f6f00063dcc00b8f6d0882494c105820f037d005e00e8f3700aa00247b7865b00063dcc044802d0042111c02d8f711ef6047400b924e80d7007479b805500123dbc2208f6d005a111c7b8865b00f6000c7b98f1f035e008402d8f7b249e2284452882d10364a1c040874d02263dfc784943309723ddc7bc847b0e2207a202dc73d22ae4a14317916b00460d940e289ca8043000c7b9823506ce27948ab8f7a803b00247b7855d003a00247b790051eda00b403b90ad1ee2157403d80031ee6065c010811d0102204c40a91331186493c1368f7b0e1a1db413192788013000c7b9800903dd008602b8f671eb100760048f6f08823db401684471ee2196c03d80031ee606cc08e9169103a3dec7ac924f00ae005e452881b0101002603d80031ee601640108f6d00d6005c11a805b0a7e150c79b91511eb24d6411e863108a619647b58f710106) (ReplayFast.packedGroup 6 0x19433f804d0c5a18bc34087ff03ba008428490f307021f1c0c7807f2be61faa032c00500ea19fc0ee804f80323f4a026c04d000a01d4318862d0c5e19fc3fe90070bce0354079404d800a01d431986310c5a18bc33f804f00ca1ff4026807907021fdc0a3815104860264a3180e481333dc408d80e301360264172946301c23b6a04cd07b01263be203cc62d0cfe1ff431785cf0fed01962f387fc809f18b4317806500f2026427984e5015e051c0a885cf0486039402780e11dc61e5c76e40d588d20822027c62f0c6618c4340804f00060b9480b8e8301123fb2027c62f0c66001406a8381070609640ca83410d1e013c1728231202d03560d98e71009d02be33f87f68133479403cc67f0ff9019633f87fd000a01d4318862f0d0201e481a904900ca06a406e903e80f319fc3fb84e509e6001431986310c5a054412180e500f1024e240828301c501e6272959701c63f3c2408ed480cb40d482480891d1100b67e78fd103523f5200bc0650809004e00990751d2a07bc8354013802602240eb908c80273a840d48eac800b098403a86330c6218bc3408235000600147f2900b002e400c04c92231e9a02bc0d28f24800b18cc13086310cfe1a0400984af000a00b4042862d0c5e1ffc010838123a100b634086310c66098400984af000a179c0424005800a01e47fa4021800e22a4284401384ae0984318862d0cfe1a0400987870276021400684ad05be0082009c2610c621a0400985e7010a488c0e640138c66000c12b82610c6218b431786810c2e08d40498005202e3ec48098e7b1fce00b40eb8ff51e22004c2569014813339e40eb8ff281070994041408d8bca1dea041c0830cfe282c06540838cfe13cc06540758c6218b4317867f0d0217e4262800100ea032c0418185044e056c04c815908f6084c0cf8ff901aa098475a8ec10bc604bc04680ee81ab032c113815b08f6067c7fc80d501bb11a491a40d58426056400084c51d6a3b042b885e3050204ba04cc0750cfe1a040418185044e056c31880d5013239d40f38fe281ab01d433f868101060614113815b01321a0433f807501060614113815b098a04bc340867f0c5e18c403a80cb08d21762041c6310cfe01d4065862d010501d6318862d00ea1314a404083898a013203ac0830f6e1a04076862d0cfe035403a87ff2905035606e8681098a18c431680e9013204bc06a85d90af6024a074c0dd01061a0407686330c5a1aac0e980e382da310a06ec68104461314505800c81071a0411180830d0203b411184c50c6218b40b980dd009a18c4316862f16a2051c7a087ef162e2d4c38f846901ad03760268b3481ab03540cf81e71d35035683882131d4d03463ad8128819f3ad40f3909681831da49aa93170f3502fe3e092fe817702ec05f81eb03e63ad205fcea70326425a05dcebb216607bc84e40b19d82428c0eb908a8153029c75a8e9b045a3aea053c0a720fe064c84240a7845e022485940a381463a9c75a81a91d35028e051907f03de41c2051c08903ae425a04ec213041641fa029c0530671026e102809d01b9025e1ce839b00e1024e00b8fe72006084c73d409181aa1122043c17b03fa1e82018c03100e2049c17e808705de024429790f324820f2c0dc83e68123024c17c809105f9021e17e800d227a00c40388149021610341758169073e0f9c1aa8087001a44f40188071021605a41f382fd029210341cf82eb05aa4904893817101d624c2018c031012743cc1f3403185fa0c4c0188063081a052417780e3111a21dc003800d0e1a114404980972a16238204bc171062600c4031870d081a001c0e3800c81270c4c01880630e1a1034003800d08a20bf40a482ef01c6223443b839b05aa09c404b930d0c364db40498d94812f0bf417780e3111a21dc30d82fd26da365c049c187079500c6049800d0062032c17e809706aa0d6c175409785fa024c006913d05aa00c4065818d02a5024e17e839b01260bac1aa8097010f0be434d8086812f0bf4920912702e203ac498823e812744f408482fd0062032c1de839b05aa00649da83d30572223444790e1118a21740c1809305de0da404b84a7088a1a7c3a394cb03da458c2b040978b0e162498782f90a5e49041e581710ede07f42a540938e9a0572048c3d9010d00c617e83570d560bf438687b70f4e0ef41cd82f30a6a129c446888f0b1e16dca5d886710ba24943dc809101260b54144827112de0aac0188883031218a405182c90dc21b8c2e6881f033202ea049c2fd07364a3417e82f90d36058a048c2f305fa024416a86ab077a14d444690e1094e161c04986df0fb61c2417c409385fa1aac1de8535111a129c2c3870d21c21edc98787ff01d20be2048c6ab077a14d4449880d0e2e0e6c44789250f722174253858f0b1622343d38289012209c44b782150062220c31482c903f220f42e686e1036d021e01a83ca810b3fc480081d71d0d020e132800c80e701cc0774081891e147203fc551294501ee07881ef049101e673d81d71fcd01de0548093038208b47fa407583160dda035c0b10019019e0d195b48077022c01d94de80c3011416e405b80b607ac0d4908680b742dc0e0908080b30da4045405587a2552427584b102ae1a12029c76f0ed233c201bc0bf03aa08ca014cea91d6e06a474e4021857a04ec0069027060a))) (q (q (ReplayFast.packedGroup 6 0x20c0108843095e1dfc0e687f70f8214e40cb821a807700bc203807f0106000401e81950076013420486d4807703842d38083011600f40ca94df007e00ec203913d006a43cc9cd80d70a721a3404191fd00fe18d43e0873f250617ec36a92a5075a043c183813907121fac074805b00a608e40e1405b80b6027c3cc909881d3048c074805b213d03a61be814f0385038601e81950106022ca6f807f280500f60458083035a00f40fd81cc81bb02fc35f40a1a6821434287851f2536086a019c7290066000a02fc0e901c1004e009805f0026028474b819f1d45036e8798037806e041a052c09b0121028600981e7042641b204fc0a12085019e05a806701da027c052850d01ba065400091730cca036a076c0a50a1a03740ca9346814340cc116904080cf03b4033406980b2000a033c0a501a6026c05a850d00d2500c06e8067014103b605280d3016a01a47c840e981da05fc07440ed81da078c0ac906e81db41dc0d4908e81d303840f5822d20d5039e04d810c81c3038483a906d03ca41f2070c0e1211a070485240e1833e084484a400f8932003a046c08d001d007600e800e81bb4bb400740db8282003a025c04b001d0366158800e81ab094c00740ad815a003a068ca1d001d032e47a800e8193479400740c78bb6003a05ed469001d02e69e1800e816f473c00740b5a55e003a059c6d9001d02be2c0800e814b15ec007409b8b7a003a04cc4fb001d025e275800e8127139400740918bda003a042c5eb001d020e2f3800e80ff1794007407d8bc6003a03ac5c1001d01c62df800e80d7282c0074033809200cc36a4065841642ca031c24f001d0166278800e8063003c2bf8000805f13cc0074005800a0194006402188d6031a001c68d00061a1200cd15300164b42007c17d006a0084084800f00b206041b4802f00620754031806b029202dc8798019070a036a02cc00f00420424017803103aa018c19280b321e607242638035077244f410c82cd097655d4115954700b2556c08e807d09da3eba031c00f02960082007c071067601d417a8031036a042400c80210e1a43cc03183dd0f4e1edc2dd82c5227a003c04883250786136cafd82bb10f201fa03cc1931fed01d603890f305ea0dac18180750212006403c803501ed01e6a2d802080eb0cec1ee82c500421c3403187b70062042400c80fd222614bc491913d077221dc048876f268500b61e18c5c804301c4157802127d204ea010c45100e243cc1ee83c3019600b409d810900f21ffc00c8083013e160c01a80c900ea449c0fa86df07e61fac07d80210c16081a03ac0cb00e20ddc268858300ea43cc1ee82c5021201fc89381f510fa0fcc406952f0041020e084801902761ffc03880cb04460154065817b005a00d406480d706ee14240fe904b23a2050a03fc1090a5e49049b880d680f30a8c87994c900e20f7403a82d70606125410a836b1f5101d6038810900ea1edc05e407580e201d40a4838680eb0cec038c10903b607540184067832a019a032c0ed000a056a02fc20b03c6056474940158d1a000c890400d966a01945a9803501ae003458b90f307b22c9a006c06516a600348798b27002a01c4062857b29e21af402f4071801a43cc593806516a60d5c9e38ad1073a4be202fc05f160d005600693c715a20e748798b2700ca2d4c1ab803525f20052032c07107a20034041806515ea0f5c5a8924102e201fc58b93f101ae444ca6d936c80cb01d40ad83d100ca2c5c0b580788107003456885232482040c0ad91270e162c5c0328af480ff03445a88079027e2cd203ccb3507a24fc40308ad116a243cc59383bd00ea056c1ab83f080eb148c006406580ea0194568807916a20fc41a7807080f312640064075877a01c68798b2680cb10ecb028b5080a30144143405f822a056a028c05115e1015643280030d190146028932f21e62bbc1de83572222003402f805115fa148c505805515da040c038941f09ca1eb202fc051136a0032028c05100aa2bb41ab80d115fe017c02a802f15d9017e04b92f880ab015457e8af1001a43cc57785810d7a473c0ad8aff022a097c05c8aea80ab076c02a8aff15e201c4879911315de248c43b861b26d9015657883c12b82076c0384051a1e62bba01cd00103823fc2016c0a50649008606684850a11005e93f80031f45001e02880b4800b088c1138184800700843169027000a00b401086330c6218bc33f86810bf208d401c8055000e000c0329001010a20f402f8259109246847dd85ab002e40c2003c055005a19fc0108005000e13942fc86810c5e18c431980390c6618c40018f15010a049438c80931dcd015601086311fe1001e096800709d2073a01cc235095e12b402a825923223fc42548001000601947438039108a022440c901b108e17847aa813b2809015611a83051fe23eec03a902b0c9e017402a821d0aba0c6c78e4075909620fc032c0031f0a40ba00bc5f90bfa45dc924801680ab193c02e916d1e0d001601080051fc100b60108075201d00860108581005901362ad957a805b0084016804d0cfe00d48798055224d013e07f80e6805b4794010c00500ea020c0278083001a18bc33f86810a12008488a8198804319fc04186810a12171433f80830d0214242388021000a18c431684a50ffe00640a8957501b218c48a9802c8043) (ReplayFast.packedGroup 6 0x238443b8917013603440434023812e021a00dc00b01a60d5c017800d002216e40ad86a9094d004600580d321e6076c017800d02b62b2c1de801b15b6003c56c86a90021006e00580d303b643cc565815b022a0e32008c0d3005e00342db8357094d0026069801d21e600bc0ed80232482449c297812100361e3c015801107a2003c05780090fd6528c8fc8538801312c425c80088047034c00e803103b602bc0178039000a00940e680230355009600580d303b600bc00d878f004a00ac87981870efe00dc062801d006200e400280af015a00cc04b84af004e4202012c00b01a643cc0c3877f03b600dc062801d006200e41b580af015a00bc072815b03a247d41c580332186025c000871b004900e600580d3015e02b487981db006a031401b877f20b200ce04b81fc8063034c1ab835d21e62c42009c01307a500be0578062805b02bc0aa401781a6091400b800c8057011c06f4029805201dc0419021005201dc0418038805302bc02f4027805202240eb909880270e7c1ce8bbc8013119c009400583360012003c195000b1d8c0578063039a49048798027005600b40f8800b000a14fc004877f201a020c2578006805b01d4068402b8016009c92087f6804f02bc0524015802a00c43f1402582f6014a011c04322f9008604b80b2803b026c05780c7015e018c00580af00d600741b4808b0136024431e800129f21fdc4218022803b002c04d80af01220004a7c87f721ea007404a80410d1a210c03b401d815e002c04d8091000253e424187f6803316ec8898353058a1d34491892912564d8c9d088771016209c0dd832b06521e74016811e802f2004566400b80b201aa001c003001600640f381ef015e429a001c0190006002c848820b002d0066001800b1d4e3ac40f18017815e033a005c0030016005c05d8083219207cc8514017802e000c05180830161005e05780030016006496e802f002e45640af91fd00f60a6c028816f01c5005e05780030016006496e802f00e20264247868d004216a400b81b304ba01ec14d811700a1006696e8ef503de02bc77e400b8006002c05d8eb51d4e00bc00c865900d1006681280cb0a82035a00bc08102bd002e0418ec08007000c00583e5015e02a2005c65b00d2000c00b800b00323ac40ac8eb500fa3b0200cc003002e002c0448213214e01f485740179ab6084c709400b810a488c03981cc800700940058019000601c40498471004e02f400e915d002e12fa013c0930a925202001c025000600667158df90c621162001c025007612a400180d90066456425784ad2322006412380270055000e01d8059004a000c842403b8076002c83c80af013900ee00580250076036400c809b215616b41058515216500ee8ac800b004a12d42598035232200648558247041642cc293852900573e8478d90c51f96431c798805d21e250a200ec0652155002e0128e9b1d7618c400e83f9001600d48a9401d9ab611c48ad85152aa2176400e4025804a3a6c6ad80af1d6a05fc758802b1d7e00ce254916e805702bc3c98eb4804f12a428e4025806606440c9866d015e0094853803b232209ec7e384af012612b478c9159217601847cb86931096214441f802b103223bc013827f01ca3bf201dc193032202bc8538e1d01364a42019c66d014e064483c80832115000e32d80028047008c03740318cae000a011c02303de01e2011ce7703d639f2010c08d0b5a00c4048400980c2036a000c0af0012015c000800300661b5406a8075017d000602b8009007a01fc01180010f820134299400180ae002401e8023004201fc00084ab009a16b2010c0570012008401e807f09ee1b4c31a93ff0a72068405040238012015c01e84ad095e008c36a803e804700ec0048057007a12bc011403b8012015c01e84af0076019c047840f009e1b5201ec0cd00be02d4036840f0daa01d40424025805e0322004c0c9005e015c31b80090daa3d1c3fb92a501ce101c97e81ab004a0122004d15925fa4ab424e840723fa015c01e80c9007602dc3e086370096016c0d580092af601be8088e7b03e63fd2004d15925fa4ab424e840723fa015c01e80c9007602dc3e086370096016c00491910cce08a401b8eb7216e07cc84c405b8006197400440578e5a032201ec63700ae1f04025803c80af039c01e4049a5fa101c0d94025a2ce525a004c641004a06ac0b881b3069a08d41b3877f006e3cbc75b8f9d218238947118fc91dfe015c31488d3001100ce00186d50f82196c03f8083006614ca011c0490f82020c03f92ff01f61b0436780230a7200ec02d80330041016e03f8001257a196c0e6819704d5014e0fe90b6809301fc0418001282e012402d80530041016e04185fb009f1f0415f8538809b020c03b80338a1a020c3169121002e00cc00180d70daa4d043e08539000e01bc027403f807e4d0403f808301b900fe01f8003007601340e5919104cd013603f8001009a020ca5b403f80fe000401f8053809a073201fc63922b2020c27b86d301f6008a01ec1fd01ad00ee000807f227a00ec01e808325fa06ac01f81b328461274a1a90f3006a1a3402984ab011a45bc287805b009217ec3c080b726b2070c061405b80b60eb41b5405b896e0c3c1b540538c6e13dc8fa81d10e8a1b5a01fc4af009a47d40e88745009100f601a90f30d1a)) (q (ReplayFast.packedGroup 4 0x3aca009c0130172000a000c0190001006e06980368017002c02a4017801602b200ac0d301ad004e0058d188023045c000400f80161ada006c00b199900260058176800f002c5e4400583aa0002001c00b1a2d000600580d300060024017800d02b6001c0228acd001e00040a695bf0c1d000600580d3001e00bc0068009000e011456685b9000a02bc001815b00ea02443b48097000207f40bd9355018224d449b8747106a202ca8a8147010e0e5c1da8b1305ce005c0de400f81a6000c00483c50279001e06981f0800b002c05780030fa602b2001c0d300122cfc00780030042034c0fe81f08007034c0058009029a056c017800d0d5202bc010817b0022000400e80032166447c002800700590046005801521710026069800b02b602bc00987d3078202b400483570ed600d40629355004624da004c0d303e2004c1e09355003a002c06990f3005e056c49a892502c224f44078013078200441ce800900622c448d38535003e2c0c0288add020213f40ff84b68027034c8798013227a1912009c00b01a600bc87981db02b6006c598800f02c224bc407801d0062004a00dc01b01a607c400580d3015e02b41ab8011073a43cc0ad80f5227a2c3c20588910047202c011401b8016034c1ab815b001e49042978171018a1dbc00d801d163e) (q (ReplayFast.packedGroup 2 0x54a51802103fa05ec421800b00524c4c7948010800343cc00b924102e21f4c001801d0012001c0008005098a003400983531cc1000e00a802103f9000605790f3224e03ac9208171016e001c002800d0002000a003c10521e6001c055800e802f02bc8798105002a005c3bf801b00664062008cefb0022) (ReplayFast.packedGroup 1 0x1a801707a2449c00087610005000600b912707a20004001c7eb096201aa000d0f3005e02bc000801707a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31667 : (runProg 6 (evenMask 217) (s31667,get4 s31667 0) p31667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h64 h76 h79 h80 h88 h96 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z923,Z4370,Z923,Z923⟩,⟨(R Z1788 u39 39),Z5362,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2510 113),(R Z6568 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3579,Z7752,(R Z163 u12 12)⟩,⟨Z1102,Z4575,Z1102,Z1102⟩,⟨Z1943,Z5546,Z1943,Z1943⟩,⟨Z2670,(R (R Z6825 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z342 103),Z3818,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1349,Z4813,Z1349,Z1349⟩,⟨Z2073,(R Z5720 u96 96),Z2073,Z2073⟩,⟨(R u103 Z2829 103),(R Z7026 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z542 76),Z4130,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1484 93),Z5090,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6187 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R Z3049 u124 124),Z7515,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z960,Z4435,Z960,Z960⟩,⟨Z1826,Z5407,Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z6644,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z190,Z3637,(R Z7786 u64 64),Z190⟩,⟨(R Z1147 u88 88),Z4675,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,(R Z5602 u96 96),Z1972,Z1972⟩,⟨Z2736,Z6848,Z2736,Z2736⟩⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨Z1375,Z4837,Z1375,Z1375⟩,⟨(R u106 Z2173 106),Z5774,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2869,Z7221,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z605 76),Z4155,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1505 29),Z5114,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7552,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7698,(R u65 Z65 65)⟩,⟨Z999,Z4496,Z999,Z999⟩,⟨Z1847,(R Z5454 u96 96),Z1847,Z1847⟩,⟨Z2575,(R Z6700 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z276,Z3690,Z7830,Z276⟩,⟨(R Z1199 u88 88),Z4731,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5646,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2769,(R Z6877 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),Z3979,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z4859,Z1407,Z1407⟩,⟨Z2197,Z5868,Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z7317,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4258,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1557 29),(R Z5138 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,Z7586,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z7724,(R u1 Z102 1)⟩,⟨Z1035,(R Z4536 u96 96),Z1035,Z1035⟩,⟨Z1863,(R Z5510 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z295,Z3762,Z295,Z295⟩,⟨Z1317,Z4789,Z1317,Z1317⟩,⟨(R Z2055 u39 39),Z5693,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2791,(R (R Z6977 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4015,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u60 Z1431 60),Z4897,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2237 u111 111),Z6024,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4310,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,Z6504,Z2472,Z2472⟩,⟨Z3244,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R (R Z7663 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z930,(R Z4380 u96 96),Z930,Z930⟩,⟨(R u103 Z1797 103),(R Z5372 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3596,(R Z7758 u64 64),(R Z167 u12 12)⟩,⟨(R Z1118 u24 24),Z4586,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨Z2677,Z6831,Z2677,Z2677⟩⟩,⟨⟨Z353,Z3825,Z353,Z353⟩,⟨Z1355,Z4820,Z1355,Z1355⟩,⟨Z2082,(R Z5738 u96 96),Z2082,Z2082⟩,⟨(R u103 Z2833 103),(R (R Z7083 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z548 76),Z4136,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1489 93),Z5097,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6200,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3055 60),Z7520,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R (R Z7683 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z971,(R Z4470 u96 96),Z971,Z971⟩,⟨Z1830,(R Z5420 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2531 49),(R Z6652 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,Z7801,(R u65 Z226 65)⟩,⟨Z1167,Z4687,Z1167,Z1167⟩,⟨(R u103 Z2004 103),(R Z5607 u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2748,Z6854,Z2748,Z2748⟩⟩,⟨⟨(R Z401 u80 80),Z3876,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1383,Z4843,Z1383,Z1383⟩,⟨(R u106 Z2177 106),Z5803,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2877,(R (R Z7235 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4168,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1509 29),Z5121,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),(R (R Z6403 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7567 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z7705,(R u65 Z69 65)⟩,⟨Z1009,Z4512,Z1009,Z1009⟩,⟨Z1851,(R Z5460 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2579 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3722,(R Z7836 u64 64),Z283⟩,⟨(R u29 Z1267 29),Z4755,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2042,(R Z5657 u96 96),Z2042,Z2042⟩,⟨Z2775,(R (R Z6889 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z476,Z3991,Z476,Z476⟩,⟨Z1411,Z4867,Z1411,Z1411⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,⟨(R u60 Z2947 60),(R (R Z7332 u24 24) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u79 Z767 79),Z4273,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5144 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6465 u24 24) u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3205,Z7616,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R Z7732 u64 64),(R u65 Z116 65)⟩,⟨Z1039,(R Z4547 u96 96),Z1039,Z1039⟩,⟨Z1867,Z5526,Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z299,Z3767,Z299,Z299⟩,⟨Z1327,Z4797,Z1327,Z1327⟩,⟨(R u103 Z2060 103),Z5698,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2805,Z6982,Z2805,Z2805⟩⟩,⟨⟨Z502,Z4030,Z502,Z502⟩,⟨(R u76 Z1453 76),Z5073,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2242,(R (R Z6055 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u60 Z3005 60),(R Z7500 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4326 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u42 42),Z5182,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2482 u111 111),Z6520,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3261 u111 111),(R (R Z7646 u24 24) u88 88),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R (R Z7667 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z934,Z4406,Z934,Z934⟩,⟨Z1818,Z5378,Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6608,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3616,Z7771,(R u76 Z176 76)⟩,⟨Z1128,Z4601,Z1128,Z1128⟩,⟨Z1957,Z5580,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R Z6838 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3830,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1359,Z4826,Z1359,Z1359⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5743 u96 96),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2843,(R (R Z7111 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u79 Z556 79),Z4143,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1495 93),Z5102,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),(R Z6232 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3062 60),Z7532,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z986,Z4475,Z986,Z986⟩,⟨Z1834,Z5437,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3651,(R Z7817 u64 64),Z247⟩,⟨(R Z1172 u24 24),Z4702,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2013 103),Z5620,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2753,Z6858,Z2753,Z2753⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3880,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1393,Z4848,Z1393,Z1393⟩,⟨(R u106 Z2182 106),Z5853,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2887,Z7278,Z2887,Z2887⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4172,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5127 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6416,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7571 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R Z7711 u64 64),Z88⟩,⟨Z1018,(R Z4518 u96 96),Z1018,Z1018⟩,⟨Z1855,Z5471,Z1855,Z1855⟩,⟨(R u49 Z2589 49),Z6766,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,⟨(R u93 Z1287 93),Z4759,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2046,(R Z5662 u96 96),Z2046,Z2046⟩,⟨Z2780,(R (R Z6959 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z486 76),Z4002,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1415,Z4874,Z1415,Z1415⟩,⟨Z2218,Z5992,Z2218,Z2218⟩,⟨Z2964,(R (R Z7337 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4280,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5151,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2383 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R (R Z7634 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z7736,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z4552 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5531,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2646 60),(R Z6817 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1331,(R Z4802 u96 96),Z1331,Z1331⟩,⟨(R u103 Z2064 103),Z5704,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2815,Z6990,Z2815,Z2815⟩⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,⟨(R u29 Z1470 29),(R Z5077 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),Z6080,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3011,(R (R Z7504 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z896,Z4347,Z896,Z896⟩,⟨(R u106 Z1749 106),Z5322,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6536,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3298,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R (R Z7671 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z953,(R Z4426 u96 96),Z953,Z953⟩,⟨Z1822,Z5386,Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R Z6628 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3620,Z7780,(R u76 Z184 76)⟩,⟨(R Z1143 u88 88),Z4607,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,Z5593,Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z6842,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨Z1368,Z4832,Z1368,Z1368⟩,⟨(R u106 Z2166 106),(R Z5749 u96 96),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7153,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4148 u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1501 29),Z5106,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2307 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3072 60),Z7548,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,Z7692,(R u1 Z45 1)⟩,⟨Z992,Z4492,Z992,Z992⟩,⟨Z1838,(R Z5443 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R Z6685 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3675,(R Z7822 u64 64),Z267⟩,⟨(R Z1195 u88 88),Z4707,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2022 103),Z5638,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2762,(R Z6868 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z4854 u96 96),Z1401,Z1401⟩,⟨(R u106 Z2186 106),Z5859,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2893,Z7310,Z2893,Z2893⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R Z1552 u96 96),Z5133,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2338 45),Z6436,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3180 u64 64),(R (R Z7576 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z7716,(R u1 Z92 1)⟩,⟨Z1025,(R Z4531 u96 96),Z1025,Z1025⟩,⟨Z1859,Z5497,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨Z1309,Z4766,Z1309,Z1309⟩,⟨Z2050,Z5671,Z2050,Z2050⟩,⟨Z2784,(R (R Z6973 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u106 Z492 106),(R Z4007 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u60 Z1422 60),Z4892,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨Z2990,(R (R Z7489 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z793 16),Z4295,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2448 16),(R (R Z6488 u24 24) u88 88),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨(R Z3234 u64 64),(R (R Z7638 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,Z7743,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z5537 u96 96),Z1924,Z1924⟩,⟨Z2660,(R (R Z6821 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u79 Z334 79),Z3806,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,Z4808,Z1343,Z1343⟩,⟨Z2068,(R Z5713 u96 96),Z2068,Z2068⟩,⟨(R u103 Z2821 103),Z7013,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z536 u12 12),Z4046,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),Z5086,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6124 u24 24) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3043,(R (R Z7508 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z907,Z4355,Z907,Z907⟩,⟨Z1761,Z5347,Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7655 u24 24) u88 88),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R (R Z7660 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z924,Z4374,Z924,Z924⟩,⟨Z1789,(R Z5367 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6572,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z164,Z3589,(R Z7753 u64 64),Z164⟩,⟨Z1114,Z4576,Z1114,Z1114⟩,⟨Z1945,Z5554,Z1945,Z1945⟩,⟨Z2673,(R (R Z6826 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u79 Z343 79),Z3820,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1352,Z4814,Z1352,Z1352⟩,⟨Z2074,(R Z5721 u96 96),Z2074,Z2074⟩,⟨(R u103 Z2830 103),Z7032,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4132,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1485 93),(R Z5091 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z6188 u24 24) u88 88),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨(R Z3050 u124 124),Z7516,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R (R Z7678 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z962,Z4450,Z962,Z962⟩,⟨Z1827,Z5408,Z1827,Z1827⟩,⟨(R u49 Z2528 49),Z6645,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7790 u64 64),(R u1 Z195 1)⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨Z1974,(R Z5603 u96 96),Z1974,Z1974⟩,⟨Z2743,Z6849,Z2743,Z2743⟩⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,⟨Z1380,(R Z4838 u96 96),Z1380,Z1380⟩,⟨(R u106 Z2174 106),Z5781,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2871,(R (R Z7227 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z606 76),Z4156,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1506 29),Z5115,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z6288,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7555,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z7699,(R u65 Z66 65)⟩,⟨Z1003,Z4498,Z1003,Z1003⟩,⟨Z1848,(R Z5455 u96 96),Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6704,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,Z3691,(R Z7832 u64 64),Z277⟩,⟨Z1254,Z4752,Z1254,Z1254⟩,⟨(R (R u103 Z2029 103) u111 111),Z5648,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2772,(R Z6880 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z455 u77 77),Z3980,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1408,Z4863,Z1408,Z1408⟩,⟨Z2198,(R (R Z5906 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7318,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4262,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5139 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3197,(R Z7587 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,(R Z7729 u64 64),(R u1 Z103 1)⟩,⟨(R Z1036 u88 88),(R Z4538 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,Z5515,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,Z3763,Z296,Z296⟩,⟨Z1321,Z4790,Z1321,Z1321⟩,⟨(R u103 Z2057 103),Z5694,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2794,(R (R Z6979 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u76 Z499 76),Z4016,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1441,Z4899,Z1441,Z1441⟩,⟨(R Z2238 u111 111),(R Z6028 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3000 60),Z7496,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4312,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,Z6508,Z2473,Z2473⟩,⟨(R Z3258 u111 111),(R (R Z7643 u24 24) u88 88),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R (R Z7664 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z931,Z4384,Z931,Z931⟩,⟨(R u103 Z1809 103),Z5373,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2515 113),Z6596,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3613,(R Z7762 u64 64),(R u76 Z172 76)⟩,⟨(R Z1119 u24 24),Z4587,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1949,Z5576,Z1949,Z1949⟩,⟨(R Z2678 u124 124),Z6833,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z354,Z3826,Z354,Z354⟩,⟨Z1356,Z4821,Z1356,Z1356⟩,⟨Z2083,(R Z5739 u96 96),Z2083,Z2083⟩,⟨Z2835,Z7088,Z2835,Z2835⟩⟩,⟨⟨(R u79 Z550 79),Z4138,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1490 93),Z5098,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6208,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),Z7522,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z983,(R Z4471 u96 96),Z983,Z983⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7803,(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z4691,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2007 103),Z5608,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2749,(R Z6855 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R Z402 u88 88),Z3877,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1384,Z4844,Z1384,Z1384⟩,⟨(R u106 Z2178 106),Z5807,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2878,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4169,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1510 29),Z5122,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2325 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7568 u24 24) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7706,(R u65 Z70 65)⟩,⟨(R Z1014 u24 24),(R Z4513 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1852,(R Z5462 u96 96),Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z6725,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z284,Z3725,Z7840,Z284⟩,⟨Z1278,Z4756,Z1278,Z1278⟩,⟨Z2043,(R Z5658 u96 96),Z2043,Z2043⟩,⟨Z2776,(R Z6916 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3994,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1412,Z4870,Z1412,Z1412⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R u60 Z2950 60),(R (R Z7334 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4274,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1592 93),(R Z5146 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),(R (R Z6468 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z7618,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,Z7733,(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),(R Z4548 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1868,Z5527,Z1868,Z1868⟩,⟨Z2626,Z6812,Z2626,Z2626⟩⟩,⟨⟨Z300,Z3769,Z300,Z300⟩,⟨Z1328,Z4799,Z1328,Z1328⟩,⟨(R u103 Z2061 103),Z5700,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2808 u39 39),Z6984,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u106 Z503 106),Z4031,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5074,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2247,(R (R Z6056 u24 24) u88 88),Z2247,Z2247⟩,⟨(R u60 Z3006 60),(R (R Z7501 u24 24) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4327 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5183,Z1735,Z1735⟩,⟨(R (R Z2483 u80 80) u111 111),Z6524,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7647 u24 24) u88 88),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R (R Z7668 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z936,Z4407,Z936,Z936⟩,⟨Z1819,Z5381,Z1819,Z1819⟩,⟨(R u113 Z2519 113),Z6612,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3617,(R Z7775 u64 64),(R u76 Z178 76)⟩,⟨Z1131,Z4602,Z1131,Z1131⟩,⟨Z1962,Z5586,Z1962,Z1962⟩,⟨Z2705,Z6839,Z2705,Z2705⟩⟩,⟨⟨Z360,Z3832,Z360,Z360⟩,⟨Z1360,(R Z4827 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R Z5745 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R (R Z7116 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u79 Z557 79),(R Z4145 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1497 93),Z5103,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2304 45),Z6244,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3066 60),Z7533,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7688,(R u1 Z42 1)⟩,⟨Z988,Z4476,Z988,Z988⟩,⟨Z1835,Z5438,Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R Z6672 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3653,Z7818,Z261⟩,⟨(R Z1173 u24 24),Z4703,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2015 103),Z5621,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2754,Z6863,Z2754,Z2754⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1394,(R Z4849 u96 96),Z1394,Z1394⟩,⟨(R u106 Z2183 106),Z5855,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2889 u88 88),(R Z7292 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4175,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1534 93),Z5128,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6424,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7572 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7712,(R u1 Z89 1)⟩,⟨Z1019,(R Z4519 u96 96),Z1019,Z1019⟩,⟨Z1856,Z5475,Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6770,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z288,Z3737,Z288,Z288⟩,⟨(R u93 Z1292 93),Z4762,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z5666,Z2047,Z2047⟩,⟨Z2781,Z6965,Z2781,Z2781⟩⟩,⟨⟨(R u76 Z488 76),Z4003,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1417 60),Z4875,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨(R u106 Z2978 106),(R (R Z7341 u24 24) u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4290,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5152,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2385 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R (R Z7635 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7740 u64 64),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),Z4555,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),(R Z5532 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,(R (R Z6818 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z330 103),Z3793,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1335,Z4803,Z1335,Z1335⟩,⟨(R u103 Z2065 103),(R Z5708 u96 96),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2816 103),(R Z7000 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,⟨(R u29 Z1471 29),Z5078,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6092,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3012,(R (R Z7505 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z901,Z4350,Z901,Z901⟩,⟨(R u106 Z1753 106),Z5335,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2490 49),Z6540,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3304,(R (R Z7652 u24 24) u88 88),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z954,(R Z4427 u96 96),Z954,Z954⟩,⟨Z1823,Z5388,Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z6632,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3632,(R Z7781 u64 64),(R u76 Z185 76)⟩,⟨(R Z1144 u88 88),Z4615,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z5594,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z6843,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3861,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1369,Z4833,Z1369,Z1369⟩,⟨(R u106 Z2170 106),(R Z5752 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7158,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4151,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1502 29),Z5109,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2309 45),Z6252,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7549,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3470,Z7694,(R u65 Z62 65)⟩,⟨Z993,Z4493,Z993,Z993⟩,⟨Z1839,Z5449,Z1839,Z1839⟩,⟨(R u113 Z2556 113),(R Z6688 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z269,Z3677,Z7823,Z269⟩,⟨(R Z1196 u88 88),Z4708,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5641,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2763,Z6869,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R Z4855 u96 96),Z1402,Z1402⟩,⟨(R u106 Z2187 106),Z5862,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u49 Z2895 49),Z7313,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z682 16),Z4186,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,Z5134,Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6440,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3527,(R Z7717 u64 64),(R u1 Z99 1)⟩,⟨Z1029,(R Z4532 u96 96),Z1029,Z1029⟩,⟨Z1860,Z5499,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6799,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3758,Z292,Z292⟩,⟨Z1310,Z4767,Z1310,Z1310⟩,⟨(R Z2052 u39 39),Z5675,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2785,(R (R Z6974 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u106 Z495 106),(R Z4008 u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1424,Z4893,Z1424,Z1424⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨(R u106 Z2991 106),Z7490,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u16 Z797 16),Z4296,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2450 16),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3235 u64 64),(R (R Z7639 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z7745,Z141⟩,⟨(R u93 Z1077 93),Z4571,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5538 u96 96),Z1936,Z1936⟩,⟨Z2661,(R (R Z6822 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3811,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1344,Z4809,Z1344,Z1344⟩,⟨Z2070,(R Z5715 u96 96),Z2070,Z2070⟩,⟨Z2822,Z7016,Z2822,Z2822⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4047,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1475 29),Z5087,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u76 Z2275 76),Z6136,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3046 u124 124),(R (R Z7509 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z908,Z4362,Z908,Z908⟩,⟨Z1765,Z5353,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6556,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3314 u96 96),(R (R Z7656 u24 24) u88 88),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R (R Z7661 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z926,(R Z4378 u96 96),Z926,Z926⟩,⟨(R Z1791 u39 39),(R Z5368 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2512 113),Z6576,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3591,Z7754,(R Z165 u12 12)⟩,⟨(R Z1116 u24 24),Z4583,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,Z5555,Z1946,Z1946⟩,⟨(R Z2675 u124 124),(R (R Z6827 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3821,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1353,(R Z4815 u96 96),Z1353,Z1353⟩,⟨Z2075,(R Z5723 u96 96),Z2075,Z2075⟩,⟨Z2831,(R Z7036 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4134,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1486 93),Z5093,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u76 Z2286 76),Z6192,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3051,Z7517,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z35,Z3386,(R (R Z7680 u24 24) u88 88),Z35⟩,⟨Z967,Z4452,Z967,Z967⟩,⟨Z1828,Z5410,Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z6647,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z218,Z3641,Z7797,Z218⟩,⟨Z1160,Z4678,Z1160,Z1160⟩,⟨Z1975,(R Z5604 u96 96),Z1975,Z1975⟩,⟨Z2745,Z6850,Z2745,Z2745⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨Z1381,Z4839,Z1381,Z1381⟩,⟨(R u106 Z2175 106),Z5782,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2872,(R (R Z7230 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z607 76),Z4166,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1507 29),(R Z5116 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,Z7564,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,Z7702,(R u65 Z67 65)⟩,⟨Z1004,Z4507,Z1004,Z1004⟩,⟨Z1849,(R Z5458 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2577 49),(R Z6708 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,Z3716,Z7833,Z281⟩,⟨(R u29 Z1255 29),Z4753,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R Z5653 u96 96),Z2030,Z2030⟩,⟨Z2773,(R Z6883 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,⟨Z1409,Z4864,Z1409,Z1409⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R Z7319 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4266,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),(R Z5142 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6460 u24 24) u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3199,Z7612,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3534,Z7730,(R u1 Z104 1)⟩,⟨(R Z1037 u88 88),(R Z4539 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1865,Z5516,Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z6807,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z297,Z3764,Z297,Z297⟩,⟨Z1322,Z4793,Z1322,Z1322⟩,⟨(R u103 Z2058 103),Z5696,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2796,(R (R Z6980 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4026,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u76 Z1442 76),Z4900,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2240 u111 111),Z6036,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u60 Z3003 60),Z7498,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4314,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5179,Z1712,Z1712⟩,⟨Z2475,Z6512,Z2475,Z2475⟩,⟨Z3259,(R (R Z7644 u24 24) u88 88),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,(R (R Z7665 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z932,Z4386,Z932,Z932⟩,⟨(R u103 Z1810 103),Z5376,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2516 113),(R Z6600 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z173,Z3614,Z7769,Z173⟩,⟨(R Z1121 u24 24),Z4588,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1950,Z5577,Z1950,Z1950⟩,⟨(R Z2679 u124 124),Z6834,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),Z3827,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1357,Z4822,Z1357,Z1357⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5741 u96 96),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2840,Z7105,Z2840,Z2840⟩⟩,⟨⟨(R u79 Z551 79),Z4140,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1492 93),Z5100,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2300 45),Z6212,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3060 60),Z7524,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z7685 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z984,(R Z4472 u96 96),Z984,Z984⟩,⟨Z1832,(R Z5432 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,Z7806,(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z4694,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2009 103),Z5612,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2750,Z6856,Z2750,Z2750⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3878,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1385,Z4845,Z1385,Z1385⟩,⟨(R u106 Z2179 106),Z5809,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2880,Z7242,Z2880,Z2880⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4170,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1531 93),Z5123,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6408,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7569 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,Z7707,(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),(R Z4515 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1853,(R Z5463 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2587 49),(R (R Z6736 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3729,(R Z7841 u64 64),Z285⟩,⟨(R u93 Z1281 93),(R Z4757 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R Z5659 u96 96),Z2044,Z2044⟩,⟨Z2777,(R (R Z6920 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3998,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1413,Z4871,Z1413,Z1413⟩,⟨Z2215,(R (R Z5984 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u60 Z2959 60),(R (R Z7335 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4276,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5147 u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2364 109),(R (R Z6472 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,(R Z7632 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7734,(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),(R Z4550 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1869,Z5528,Z1869,Z1869⟩,⟨Z2628,Z6813,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z3771,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1329,Z4800,Z1329,Z1329⟩,⟨(R u103 Z2062 103),Z5701,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2810 u39 39),Z6986,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z504 106),Z4032,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1468 29),Z5075,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2248 60),Z6060,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3007 60),(R (R Z7502 u24 24) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z883,(R Z4328 u96 96),Z883,Z883⟩,⟨(R Z1736 u42 42),Z5185,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6528,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3292,(R (R Z7649 u24 24) u88 88),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R (R Z7669 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z941,Z4415,Z941,Z941⟩,⟨Z1820,Z5384,Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z6620,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3618,Z7776,(R u76 Z181 76)⟩,⟨Z1140,Z4603,Z1140,Z1140⟩,⟨Z1963,(R Z5587 u96 96),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6840,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3854,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1362,Z4828,Z1362,Z1362⟩,⟨(R u106 Z2164 106),(R Z5746 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2852,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z593 76),(R Z4146 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5104 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2305 45),(R (R Z6245 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3067 60),Z7546,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z7689,(R u1 Z43 1)⟩,⟨Z989,Z4479,Z989,Z989⟩,⟨Z1836,Z5439,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z3671,Z7820,Z262⟩,⟨Z1190,Z4704,Z1190,Z1190⟩,⟨(R u103 Z2016 103),Z5623,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2755,Z6864,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R Z4850 u96 96),Z1395,Z1395⟩,⟨(R u106 Z2184 106),Z5856,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2891 u88 88),Z7307,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4182,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5129,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6428,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7573 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3508,Z7713,(R u1 Z90 1)⟩,⟨Z1023,(R Z4520 u96 96),Z1023,Z1023⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6793,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z3738,Z289,Z289⟩,⟨Z1304,Z4763,Z1304,Z1304⟩,⟨Z2048,Z5667,Z2048,Z2048⟩,⟨Z2782,(R (R Z6971 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4005 u96 96),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1418,Z4889,Z1418,Z1418⟩,⟨Z2224,Z6000,Z2224,Z2224⟩,⟨(R u106 Z2982 106),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u16 Z791 16),Z4292,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5153,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),(R (R Z6485 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),(R (R Z7636 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z7741,(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),Z4556,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5533 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2648 60),(R (R Z6819 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u79 Z331 79),Z3794,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1337,Z4804,Z1337,Z1337⟩,⟨(R u103 Z2066 103),(R Z5711 u96 96),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2818,Z7004,Z2818,Z2818⟩⟩,⟨⟨Z532,Z4043,Z532,Z532⟩,⟨(R u29 Z1472 29),Z5079,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2269 106),Z6093,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3018,(R (R Z7506 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z905,Z4351,Z905,Z905⟩,⟨(R u106 Z1755 106),(R Z5341 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2495 49),Z6544,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3311 u124 124),(R (R Z7653 u24 24) u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3363,(R (R Z7674 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z958,(R Z4428 u96 96),Z958,Z958⟩,⟨Z1824,Z5389,Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z6636,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3633,Z7782,Z186⟩,⟨(R Z1145 u88 88),Z4616,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,(R Z5598 u96 96),Z1969,Z1969⟩,⟨Z2731,Z6846,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z371 16),Z3864,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1370,Z4834,Z1370,Z1370⟩,⟨(R u106 Z2171 106),Z5757,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7172 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z600 76),Z4152,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1503 29),Z5110,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2310 45),Z6264,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7550,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7695,(R u65 Z63 65)⟩,⟨Z997,Z4494,Z997,Z997⟩,⟨Z1845,Z5450,Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z6692,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z273,Z3679,Z7824,Z273⟩,⟨(R Z1197 u88 88),Z4715,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5643,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2764,Z6872,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z4857 u96 96),Z1404,Z1404⟩,⟨(R u106 Z2188 106),Z5864,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2921 113),Z7314,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z4187,Z696,Z696⟩,⟨(R u29 Z1554 29),Z5136,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6444,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3182 u64 64),Z7582,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,Z7720,(R u1 Z100 1)⟩,⟨Z1030,(R Z4534 u96 96),Z1030,Z1030⟩,⟨Z1861,Z5501,Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6800,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,⟨Z1315,Z4787,Z1315,Z1315⟩,⟨(R Z2053 u39 39),Z5676,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2786,(R (R Z6975 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u76 Z496 76),Z4011,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u60 Z1426 60),Z4894,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨(R u106 Z2992 106),Z7492,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4298,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2453 16),Z6496,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3237,(R (R Z7640 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z160,Z3577,Z7748,Z160⟩,⟨Z1091,Z4572,Z1091,Z1091⟩,⟨Z1937,(R Z5540 u96 96),Z1937,Z1937⟩,⟨Z2664,(R (R Z6823 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u103 Z336 103),Z3813,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1347,Z4811,Z1347,Z1347⟩,⟨Z2071,(R Z5716 u96 96),Z2071,Z2071⟩,⟨(R u103 Z2823 103),Z7017,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4048,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1477 29),Z5088,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2277 76),Z6184,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3047 u124 124),(R (R Z7510 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z920,Z4363,Z920,Z920⟩,⟨(R Z1786 u39 39),Z5357,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2508 113),Z6560,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3315 u96 96) u124 124),(R (R Z7657 u24 24) u88 88),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R (R Z7662 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z927,(R Z4379 u96 96),Z927,Z927⟩,⟨(R u103 Z1796 103),(R Z5371 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2513 113),Z6580,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3594,Z7757,(R Z166 u12 12)⟩,⟨(R Z1117 u24 24),Z4584,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,Z5572,Z1947,Z1947⟩,⟨(R Z2676 u124 124),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3823,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1354,Z4817,Z1354,Z1354⟩,⟨Z2076,(R Z5724 u96 96),Z2076,Z2076⟩,⟨(R u103 Z2832 103),(R Z7067 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4135,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 Z1488 93),Z5096,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6196,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),Z7519,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z36 1)⟩,⟨Z969,Z4455,Z969,Z969⟩,⟨Z1829,Z5411,Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6648,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7798,(R u65 Z221 65)⟩,⟨Z1161,Z4679,Z1161,Z1161⟩,⟨Z1976,(R Z5606 u96 96),Z1976,Z1976⟩,⟨Z2747,Z6851,Z2747,Z2747⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3875,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,Z4840,Z1382,Z1382⟩,⟨(R u106 Z2176 106),Z5802,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2874,(R (R Z7231 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z611 76),Z4167,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1508 29),Z5118,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z6359,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7566 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,Z7703,(R u65 Z68 65)⟩,⟨Z1005,Z4511,Z1005,Z1005⟩,⟨Z1850,(R Z5459 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2578 49),(R Z6712 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z3719,Z7834,Z282⟩,⟨(R u29 Z1266 29),Z4754,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2041,(R Z5654 u96 96),Z2041,Z2041⟩,⟨Z2774,Z6887,Z2774,Z2774⟩⟩,⟨⟨Z465,Z3990,Z465,Z465⟩,⟨Z1410,Z4866,Z1410,Z1410⟩,⟨Z2209,Z5964,Z2209,Z2209⟩,⟨Z2946,Z7323,Z2946,Z2946⟩⟩,⟨⟨(R Z722 u77 77),(R Z4270 u96 96),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1568 29),(R Z5143 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6464 u24 24) u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3200,Z7613,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R Z7731 u64 64),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R Z4546 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,(R Z5521 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6809,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z3765,Z298,Z298⟩,⟨Z1323,Z4794,Z1323,Z1323⟩,⟨(R u103 Z2059 103),Z5697,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2802,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4027,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u76 Z1447 76),Z4903,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R Z2241 u111 111),Z6052,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3004 60),Z7499,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u42 42),Z5181,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2478,Z6516,Z2478,Z2478⟩,⟨(R Z3260 u111 111),(R (R Z7645 u24 24) u88 88),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z933,Z4402,Z933,Z933⟩,⟨Z1815,Z5377,Z1815,Z1815⟩,⟨(R u113 Z2517 113),Z6604,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3615,Z7770,(R u76 Z175 76)⟩,⟨Z1127,Z4599,Z1127,Z1127⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨(R Z2680 u124 124),Z6837,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z357,Z3829,Z357,Z357⟩,⟨Z1358,Z4825,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5742 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2841,(R (R Z7110 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u79 Z555 79),Z4142,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1493 93),Z5101,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z6216,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3061 60),Z7525,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z40 1)⟩,⟨Z985,Z4474,Z985,Z985⟩,⟨Z1833,Z5434,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3649,(R Z7811 u64 64),(R Z244 u77 77)⟩,⟨(R Z1171 u24 24),Z4696,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2010 103),Z5619,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2752,Z6857,Z2752,Z2752⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3879,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1390,Z4847,Z1390,Z1390⟩,⟨(R u106 Z2180 106),Z5810,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2883,Z7276,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z615 76),Z4171,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1532 93),Z5126,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7570 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3503,Z7710,Z87⟩,⟨Z1017,(R Z4516 u96 96),Z1017,Z1017⟩,⟨Z1854,Z5468,Z1854,Z1854⟩,⟨(R u49 Z2588 49),(R Z6747 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z3732,Z286,Z286⟩,⟨(R u93 Z1286 93),Z4758,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R Z5661 u96 96),Z2045,Z2045⟩,⟨Z2778,(R (R Z6947 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3999,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1414,Z4872,Z1414,Z1414⟩,⟨Z2217,Z5988,Z2217,Z2217⟩,⟨(R u60 Z2961 60),(R (R Z7336 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4277,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1594 93),Z5148,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,(R (R Z7633 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3559,Z7735,(R u65 Z125 65)⟩,⟨Z1042,(R Z4551 u96 96),Z1042,Z1042⟩,⟨Z1870,Z5530,Z1870,Z1870⟩,⟨(R u60 Z2645 60),Z6816,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3773,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1330,Z4801,Z1330,Z1330⟩,⟨(R u103 Z2063 103),Z5703,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2813 u39 39),Z6987,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u106 Z505 106),Z4034,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1469 29),Z5076,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2250 60),Z6068,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3009 60),(R (R Z7503 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z894,Z4335,Z894,Z894⟩,⟨(R Z1737 u42 42),Z5186,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6532 u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3293,(R (R Z7650 u24 24) u88 88),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R (R Z7670 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z943,Z4420,Z943,Z943⟩,⟨Z1821,Z5385,Z1821,Z1821⟩,⟨Z2522,Z6624,Z2522,Z2522⟩⟩,⟨⟨(R u76 Z182 76),Z3619,Z7777,(R u76 Z182 76)⟩,⟨(R Z1142 u88 88),Z4604,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1964,Z5588,Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z6841,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3858,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1363,Z4829,Z1363,Z1363⟩,⟨(R u106 Z2165 106),(R Z5748 u96 96),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7127 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4147 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1500,Z5105,Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R (R Z6247 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3068 60),Z7547,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z7691,(R u1 Z44 1)⟩,⟨Z991,Z4490,Z991,Z991⟩,⟨Z1837,Z5441,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z3672,Z7821,Z263⟩,⟨Z1193,Z4706,Z1193,Z1193⟩,⟨(R u103 Z2019 103),Z5624,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,Z6867,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1396,(R Z4853 u96 96),Z1396,Z1396⟩,⟨(R u106 Z2185 106),Z5858,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2892 u88 88),(R (R Z7308 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4183,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1536 93),Z5132,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6432,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R Z7575 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,Z7715,(R u1 Z91 1)⟩,⟨Z1024,(R Z4530 u96 96),Z1024,Z1024⟩,⟨Z1858,Z5494,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z3739,Z290,Z290⟩,⟨Z1307,Z4764,Z1307,Z1307⟩,⟨Z2049,Z5668,Z2049,Z2049⟩,⟨Z2783,(R (R Z6972 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z491,(R Z4006 u96 96),Z491,Z491⟩,⟨(R u60 Z1420 60),Z4890,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2225,Z6004,Z2225,Z2225⟩,⟨(R u106 Z2989 106),(R Z7391 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u16 Z792 16),Z4294,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5155,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R (R Z6487 u24 24) u88 88),Z2435,Z2435⟩,⟨(R Z3233 u64 64),(R (R Z7637 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7742,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5536 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2651,(R (R Z6820 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z333 103),Z3799,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1342,Z4807,Z1342,Z1342⟩,⟨Z2067,(R Z5712 u96 96),Z2067,Z2067⟩,⟨(R u103 Z2819 103),(R Z7008 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4044,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1473 29),Z5083,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2270 106),Z6096,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3038,(R (R Z7507 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z906,Z4352,Z906,Z906⟩,⟨(R u106 Z1756 106),Z5342,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2505 49),Z6548,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7654 u24 24) u88 88),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,(R (R Z7676 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z959,Z4432,Z959,Z959⟩,⟨Z1825,Z5403,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6640,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3635,Z7785,(R u76 Z187 76)⟩,⟨Z1146,Z4619,Z1146,Z1146⟩,⟨Z1971,(R Z5599 u96 96),Z1971,Z1971⟩,⟨Z2734,(R Z6847 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z376 u24 24),Z3866,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1374,Z4836,Z1374,Z1374⟩,⟨(R u106 Z2172 106),Z5760,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2868,(R (R Z7203 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z601 76),Z4154,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1504 29),Z5111,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6272,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7551 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7697,(R u65 Z64 65)⟩,⟨Z998,Z4495,Z998,Z998⟩,⟨Z1846,Z5452,Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z6696,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z275,Z3689,(R Z7826 u64 64),Z275⟩,⟨(R Z1198 u88 88),Z4719,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5645,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2768,Z6875,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z3978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z4858 u96 96),Z1406,Z1406⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7316,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4188,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z5137,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z6448 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,Z7583,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3530,Z7721,(R u1 Z101 1)⟩,⟨Z1031,(R Z4535 u96 96),Z1031,Z1031⟩,⟨Z1862,Z5502,Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z294,Z3760,Z294,Z294⟩,⟨Z1316,(R Z4788 u96 96),Z1316,Z1316⟩,⟨(R Z2054 u39 39),Z5678,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2787,(R (R Z6976 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z497 76),Z4012,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u60 Z1428 60),Z4896,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2236 u111 111),Z6020,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2994 u124 124),Z7494,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4306,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5161,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),Z6500,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3242,(R (R Z7641 u24 24) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3578,Z7749,(R Z162 u12 12)⟩,⟨Z1095,Z4574,Z1095,Z1095⟩,⟨Z1940,(R Z5541 u96 96),Z1940,Z1940⟩,⟨Z2667,(R (R Z6824 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3816,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1348,Z4812,Z1348,Z1348⟩,⟨Z2072,(R Z5719 u96 96),Z2072,Z2072⟩,⟨(R u103 Z2827 103),Z7020,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z541 76),Z4126,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1483 29),Z5089,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2279 106),(R (R Z6185 u24 24) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3048 u124 124),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z921,Z4368,Z921,Z921⟩,⟨(R Z1787 u39 39),Z5358,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2509 113),Z6564,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7658 u24 24) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31667 ok31667)
