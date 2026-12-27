import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s40266 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1024123) (lf 891820486613844036) (lf 548869)) (node (lf 127005875298439) (lf 1144001175226966046) (lf 130857453863016) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 7896017198347805163550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1008905279020580916) (lf 843877) (lf 843877))) (node (node (lf 4899020807) (lf 3260681) (lf 129751499767816) (lf 4899020807)) (node (lf 11142112669538808283150) (lf 98966985932852) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769480) (lf 7379481348182792060968) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8265060184905422045248) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3506497) (lf 972886380693209102) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1144019866924638272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12396644407632502292552) (lf 9297978762848117375020) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523735119) (lf 9298167931624653324364) (lf 8523735119) (lf 8523735119))) (node (node (lf 156136825651212) (lf 3228021) (lf 972868789983297572) (lf 156136825651212)) (node (lf 532541) (lf 1135024762163740739) (lf 532541) (lf 532541)) (node (lf 1007699) (lf 7896071250339426730030) (lf 1007699) (lf 1007699)) (node (lf 69827109511271) (lf 1107970729880502284) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 1597587) (lf 16980484317) (lf 936857582399258694) (lf 1597587)) (node (lf 101716168335497) (lf 1008913530189774888) (lf 1108013064030961768) (lf 101716168335497)) (node (lf 56630151012359) (lf 864777995108745246) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990891) (lf 7379562420672666271798) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3391773) (lf 8560181037701221892104) (lf 13624254603)) (node (lf 1071961176664227982) (lf 864791194952532022) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 864783492666884136) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 9150548936441364922432) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 696341) (lf 3457353) (lf 114359142055956) (lf 696341)) (node (lf 9076653869361651925158) (lf 1144024269602144328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045637) (lf 9371846803936382615596) (lf 64327672045637) (lf 64327672045637)) (node (lf 7315726417) (lf 1008923970718318676) (lf 7315726417) (lf 7315726417))) (node (node (lf 15033958558) (lf 3441021) (lf 7305793448880598712356) (lf 15033958558)) (node (lf 4362592311) (lf 1135043453861691459) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1008901980485697582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538391) (lf 1044920335768289302) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13221568645) (lf 17114833121) (lf 1044949473161969744) (lf 13221568645)) (node (lf 7181033515) (lf 963864889196724268) (lf 1044953874094161990) (lf 7181033515)) (node (lf 44535120453701) (lf 7896125284738862252062) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 8265060179407863906358) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734477) (lf 3162407) (lf 7305649320498383061004) (lf 13758734477)) (node (lf 64324987412517) (lf 1135014320695902262) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793800333) (lf 1008898681950863400) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501035) (lf 1008916274136858696) (lf 8389501035) (lf 8389501035))) (node (node (lf 3691175943) (lf 3424599) (lf 8560172037099036901396) (lf 3691175943)) (node (lf 1116998273120780468) (lf 123156241842254) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441748167) (lf 1135001672419541036) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 9372081019704308629600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414891845003001860) (lf 136350381572163) (lf 130853024677926) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 9297915704756752678942) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 9372062977818008420398) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363702) (lf 1507483) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1108013062084804712) (lf 2617434119)) (node (lf 130303739125925) (lf 107214061289518) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906183) (lf 8265105202209998159902) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 9150593966940080570422) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 3375413) (lf 6125057700878335901710) (lf 11745222795)) (node (lf 103915996881045) (lf 105558753960000) (lf 103915996881045) (lf 103915996881045)) (node (lf 61028197523471) (lf 9297942734051098345516) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 9372081006510169096264) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851398) (lf 3162467) (lf 127553416003606) (lf 963870386419851398)) (node (lf 1548443) (lf 123151745450051) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 8264952088618760306734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676543674628493180980) (lf 1130533257969762312) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1368103) (lf 86866653634590) (lf 127556503011396) (lf 1368103)) (node (lf 1581241) (lf 6715398556030482104350) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 9150449850652492824628) (lf 1843297) (lf 1843297)) (node (lf 16712130777) (lf 15972917358) (lf 16712130777) (lf 16712130777))))) (node (node (node (node (lf 1106053) (lf 2089211) (lf 118760410406980) (lf 1106053)) (node (lf 8486322021408760414342) (lf 810740302842593320) (lf 1062957276547874884) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 9371756724247253647390) (lf 125907571875973) (lf 125907571875973)) (node (lf 942147) (lf 1008905279020630068) (lf 942147) (lf 942147))) (node (node (lf 11342520455) (lf 3195149) (lf 118759604944904) (lf 11342520455)) (node (lf 11142328850567594819598) (lf 1008905279020367907) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7181279307) (lf 7084360464600666636328) (lf 7181279307) (lf 7181279307)) (node (lf 8121032745) (lf 105558754050112) (lf 8121032745) (lf 8121032745))) (node (node (lf 10109185075051545919507) (lf 3195205) (lf 1071975468100337678) (lf 10109185075051545919507)) (node (lf 105015777091751) (lf 109956397858851) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 864785691690139692) (lf 15101206729) (lf 15101206729)) (node (lf 69826438094895) (lf 123151745450062) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1288063580368977934) (lf 3252619) (lf 108862657576996) (lf 1288063580368977934)) (node (lf 8389107765) (lf 1144031966183538774) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 9371810776238875213870) (lf 1810635) (lf 1810635)) (node (lf 66528440279095) (lf 16845488142) (lf 66528440279095) (lf 66528440279095)))) (node (node (node (lf 1409359877) (lf 2089087) (lf 138003206422598) (lf 1409359877)) (node (lf 128105521160357) (lf 878300894926897196) (lf 8707755023276515573828) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 9150449838557864919070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 7896071254737473241142) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3522845) (lf 1044953869933412360) (lf 1155085)) (node (lf 3557187603) (lf 100066497511478) (lf 3557187603) (lf 3557187603)) (node (lf 100344237589254090412032012) (lf 9150449844055423057960) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 9298167925027583557696) (lf 7449976939) (lf 7449976939))) (node (node (lf 98966046916740) (lf 3490125) (lf 130851816718356) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 1008918477656555596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879316) (lf 8265060173910305767468) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 202317522370640) (lf 1135030259721961556) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 352291) (lf 3359103) (lf 972886382169604132) (lf 352291)) (node (lf 4228309039) (lf 1144052852273938499) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 963865983540953134) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672183) (lf 16845668388) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 11074183301) (lf 17114603713) (lf 1107999867945271376) (lf 11074183301)) (node (lf 15772000427) (lf 1116987276527599660) (lf 1044953874765250640) (lf 15772000427)) (node (lf 44535120453641) (lf 9371864810638310735902) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 963870381587415094) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3457321) (lf 12349177868) (lf 25840603750411)) (node (lf 11363716799950764785700) (lf 900825483422728227) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8707800064226900869260) (lf 8265105207707556298792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 963880277192114248) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 3391835) (lf 1071975468502990868) (lf 47832447049751)) (node (lf 516157) (lf 136352529055822) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 9371909854331165917228) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306159669) (lf 1130485978969063432) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 125905692598437) (lf 878296495940796446) (lf 13154844740) (lf 125905692598437)) (node (lf 9371810785588483047582) (lf 6715389548831227346974) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338079) (lf 7527091336166825705524) (lf 6510338079) (lf 6510338079)) (node (lf 9372058511608756486326) (lf 16845930564) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 972858892499451912) (lf 10134560903)) (node (lf 846771849111306380) (lf 1008913530592428078) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035269) (lf 9150593953745941037086) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 9372080996614564446262) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3424567) (lf 7305649321597894688782) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 963877535526600768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644899552838074382) (lf 810742496161595436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 1117004865827618892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 153933104447496) (lf 3342691) (lf 118759605059606) (lf 153933104447496)) (node (lf 1564827) (lf 138549404860500) (lf 1564827) (lf 1564827)) (node (lf 123159866687688) (lf 7527091332868290822190) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104933028021) (lf 698136016963354636) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 56628540203047) (lf 86867056287774) (lf 127556637229126) (lf 56628540203047)) (node (lf 614467) (lf 783713202218582046) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 8265042163909842763828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775325369) (lf 16510050422) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347548) (lf 1044942873944719428) (lf 1597573)) (node (lf 57727112241189) (lf 900812295390167080) (lf 1062963873617641552) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 819741999237611550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 9150548929844295155764) (lf 1925349) (lf 1925349))) (node (node (lf 13490004101) (lf 3244303) (lf 7305793433487435923464) (lf 13490004101)) (node (lf 131403384971407) (lf 1116991674574110772) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 9297969753449839362088) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 1135012667535769664) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013723795) (lf 3342661) (lf 90169885884436) (lf 12013723795)) (node (lf 135802102669479) (lf 109956800512067) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718232147) (lf 9150449846254446313516) (lf 7718232147) (lf 7718232147)) (node (lf 1144045712696983726) (lf 1008923970718318670) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10551960982613777367054) (lf 3424633) (lf 129753378816036) (lf 10551960982613777367054)) (node (lf 12953559221) (lf 1135030262339436640) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 9298059828740921819182) (lf 1827019) (lf 1827019)) (node (lf 65428660084791) (lf 138001058529300) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2483134469) (lf 14093884496544365527102) (lf 1071965573368102982) (lf 2483134469)) (node (lf 1044936279962468516) (lf 900814488306286627) (lf 9002947964452679057476) (lf 1044936279962468516)) (node (lf 127007083520135) (lf 900806792127774750) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258181) (lf 9371810780636921724982) (lf 7047258181) (lf 7047258181))) (node (node (lf 5167489029) (lf 3473695) (lf 6051171644292049518604) (lf 5167489029)) (node (lf 12282405043) (lf 963870381587218467) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 900812289685913640) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 9372081002112122585152) (lf 16040960235) (lf 16040960235))) (node (node (lf 12080816260) (lf 3293523) (lf 936849887495585812) (lf 12080816260)) (node (lf 106115288719529) (lf 1144026468625399884) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426781003847) (lf 94563637772332) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679251) (lf 9150593984532266614870) (lf 7852679251) (lf 7852679251))) (node (node (lf 1400995) (lf 3473791) (lf 1108004266595762212) (lf 1400995)) (node (lf 8523341871) (lf 6715371534432717832222) (lf 8523341871) (lf 8523341871)) (node (lf 761941) (lf 1144009971320127534) (lf 761941) (lf 761941)) (node (lf 140204310421719) (lf 891802894427799588) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1105927) (lf 16711950529) (lf 129756868862060) (lf 1105927)) (node (lf 8633859947400709554314) (lf 810743601377476654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1116979577060179998) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1144014369366589494) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 3391789) (lf 972886380558991372) (lf 43432789794823)) (node (lf 134702591025331) (lf 918839882200645667) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523139599) (lf 9298167911833444024360) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 1144024264971288648) (lf 8389501005) (lf 8389501005))) (node (node (lf 100615985488007) (lf 3318163) (lf 7231862349700968775702) (lf 100615985488007)) (node (lf 516147) (lf 139646433083459) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 9298276000423524368428) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867061) (lf 1130511267736879112) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229502117) (lf 878301993499017246) (lf 15570763880) (lf 125906229502117)) (node (lf 175926223028284) (lf 774706002561171486) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604047) (lf 9297978767246163886132) (lf 8523604047) (lf 8523604047)) (node (lf 1693419988264583272) (lf 16846028880) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 91268592222216) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 1144009973803499566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 9372062969021915398174) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 7896107289032050409536) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171597) (lf 3473723) (lf 9076536752677232869390) (lf 1171597)) (node (lf 9002857885867424645268) (lf 1008913531800387648) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465229) (lf 9297969755648862617644) (lf 5436465229) (lf 5436465229)) (node (lf 1135037413930401964) (lf 1008918473160163404) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1302683) (lf 3359083) (lf 972886381230080022) (lf 1302683)) (node (lf 2056371) (lf 139648916504660) (lf 2056371) (lf 2056371)) (node (lf 136354476007624) (lf 8264961095818015064110) (lf 136354476007624) (lf 136354476007624)) (node (lf 9298276040563618513076) (lf 747682759690207244) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811120685952352403462) (lf 1008913529518686238) (lf 129756331606096) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 9297942726354516951070) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 918833285667848244) (lf 1843423) (lf 1843423)) (node (lf 136905641238745) (lf 14497022107) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1597575) (lf 114852565098911132447113276) (lf 1130537660042870852) (lf 1597575)) (node (lf 1333122667058069512) (lf 107213658636328) (lf 130856380727406) (lf 1333122667058069512)) (node (lf 47834058006599) (lf 9297978755151535980574) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 9298167918430513791028) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3424537) (lf 8707745983091911983112) (lf 2885787659)) (node (lf 855780147877691534) (lf 1144013269854748707) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710789) (lf 8264961092519480180776) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 1116998268757901376) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 172051) (lf 3260743) (lf 91269397528596) (lf 172051)) (node (lf 105015642742935) (lf 1008916280780783688) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309182611) (lf 900814488709169196) (lf 16309182611) (lf 16309182611)) (node (lf 1144045712696983726) (lf 1135030259721961550) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8191210140077751713934) (lf 3219847) (lf 882806693040783396) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 1144037461594194016) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 9298077843139431333934) (lf 2056403) (lf 2056403)) (node (lf 113039213253971786519593046) (lf 16845553686) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 4630814725) (lf 17114718431) (lf 1107994368239648838) (lf 4630814725)) (node (lf 1044936279962452104) (lf 94568939372588) (lf 1071975471724216388) (lf 1044936279962452104)) (node (lf 1035937878814244998) (lf 9298059819944828796958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 9371846809433940754486) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472331) (lf 3195173) (lf 6051207673089068548108) (lf 13758472331)) (node (lf 16308953267) (lf 1008913531129298998) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 92364614516776) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 9298077857433082495048) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838659603) (lf 3424597) (lf 1071957876316946452) (lf 5838659603)) (node (lf 136902151184565) (lf 117653516173347) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104422856248672326) (lf 1135001672419491884) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 9372062999808240975958) (lf 16443662547) (lf 16443662547))) (node (node (lf 24741763391493) (lf 105564055560256) (lf 114360350015526) (lf 24741763391493)) (node (lf 12953575583) (lf 756691604051656734) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 9150593962542034059310) (lf 15101305037) (lf 15101305037)) (node (lf 140204310323383) (lf 891803996086911014) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4764803079) (lf 139654889996480) (lf 134154915111028) (lf 4764803079)) (node (lf 59926403915789) (lf 878307492130979886) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 1008893184392724510) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1144014369366638646) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593097067773902854) (lf 3457327) (lf 6051198666989325418510) (lf 9961593097067773902854)) (node (lf 134702859493557) (lf 105558351306816) (lf 134702859493557) (lf 134702859493557)) (node (lf 61028331806735) (lf 7527055302971760164908) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792429613) (lf 9150593976835685220424) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 819742003734659206) (lf 3473761) (lf 12349259798) (lf 819742003734659206)) (node (lf 11585104751533025017898) (lf 117653516222531) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8191327264458147414166) (lf 7527082325669036064814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 118757658787848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526040113757855906) (lf 900806791725080606) (lf 16510287990) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 9150359766565317345310) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 864790089736650804) (lf 17114603743) (lf 17114603743)) (node (lf 206716307144808) (lf 16846225512) (lf 206716307144808) (lf 206716307144808)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 108860778528776) (lf 13356032135)) (node (lf 61026049810471) (lf 864790095440904244) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 8264916056523206393896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 9371846814931498893376) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155209) (lf 3375425) (lf 129751902421006) (lf 1155209)) (node (lf 65424633159703) (lf 1135012670153392192) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 819749695416352812) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960527) (lf 9150548943038434689100) (lf 7449960527) (lf 7449960527))) (node (node (lf 6241296397) (lf 3408241) (lf 1071975468637208598) (lf 6241296397)) (node (lf 9224227824150015983770) (lf 1008923977362178134) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007709) (lf 7379562416274619760686) (lf 1007709) (lf 1007709)) (node (lf 1135043461982748852) (lf 882790748511567884) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 100616656707719) (lf 1134996726899245086) (lf 15973679214) (lf 100616656707719)) (node (lf 55531042086981) (lf 7379508364282998194206) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 9298077846437966217268) (lf 15101272273) (lf 15101272273)) (node (lf 16712016057) (lf 134152767889524) (lf 16712016057) (lf 16712016057)))))) (node (node (node (node (node (lf 90119) (lf 1040507) (lf 1130512371275055172) (lf 90119)) (node (lf 6715398561535624495238) (lf 1144021518340046878) (lf 130857722298476) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 8264952079822667284510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 1116991671688085556) (lf 827459) (lf 827459))) (node (node (lf 4899020805) (lf 3293449) (lf 130851011411976) (lf 4899020805)) (node (lf 11142328850567594852390) (lf 98961684193332) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443753096) (lf 8264925063722461151272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032807) (lf 9150503900445091135552) (lf 8121032807) (lf 8121032807))) (node (node (lf 1543675923) (lf 3522881) (lf 972891878251429902) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 1144021520621748288) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085556937) (lf 9371765739143089799212) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 9371954907919625748556) (lf 8523735087) (lf 8523735087))) (node (node (lf 1279072875734794252) (lf 3277173) (lf 8560036937906308562980) (lf 1279072875734794252)) (node (lf 8389140541) (lf 1135024766928781398) (lf 8389140541) (lf 8389140541)) (node (lf 12765696389844770111562) (lf 8265006131814288850990) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69827109511255) (lf 738675560569667598) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 7158066364012550996100) (lf 16980484285) (lf 1130517868967493702) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 1134999476013858856) (lf 7674737355146901635140) (lf 128105521160359)) (node (lf 98531217821735768226848834) (lf 864777995511398430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925315) (lf 7527136373262611120182) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3440925) (lf 8707754990291166740488) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 878307492667850806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 864783493069537320) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 9298122889031309770816) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5704687637) (lf 3293515) (lf 14496727060) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 112163272900684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 918828887218683948) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657385143260479568) (lf 1135024762163740756) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1335331) (lf 3473789) (lf 972885282657959972) (lf 1335331)) (node (lf 4362592303) (lf 1144050655733727352) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1116988373153202222) (lf 1810525) (lf 1810525)) (node (lf 136905775538359) (lf 1071941933532561430) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10000375941) (lf 17114833089) (lf 1130531063778312272) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1008900880973791267) (lf 1062968272603676742) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 8265060166213724373022) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 9298077847537477845046) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3211559) (lf 972867688861040652) (lf 112711552835717)) (node (lf 64324987412501) (lf 1144014371850010678) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886822541) (lf 1116985074618368040) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742797) (lf 1117002666804363336) (lf 7315742797) (lf 7315742797))) (node (node (lf 5838659591) (lf 3490135) (lf 972891878654083092) (lf 5838659591)) (node (lf 1116994424628740264) (lf 123151745400899) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 122610110881991) (lf 1144008871808499756) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 85221547401228) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044026257412) (lf 139651063988259) (lf 936849888703545382) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9371702681051725103134) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 9372080992216517935150) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968232630) (lf 1507451) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4764917767) (lf 3195139) (lf 1108016360619688046) (lf 4764917767)) (node (lf 103915460010125) (lf 107214061338670) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 9150548917749667250206) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 9298167919530025418806) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3391797) (lf 90169483231246) (lf 10671480967)) (node (lf 134702859460773) (lf 107215269298240) (lf 134702859460773) (lf 134702859460773)) (node (lf 100949364644900102929465414) (lf 9371729710346070769708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 112155823816780) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551422750854) (lf 3195235) (lf 129752439291926) (lf 7896026205551422750854)) (node (lf 2056381) (lf 123158389325908) (lf 2056381) (lf 2056381)) (node (lf 123709622509769) (lf 9297969756748374245422) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320629) (lf 1130534357481406472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 30239724216359) (lf 107212987547678) (lf 130855037943876) (lf 30239724216359)) (node (lf 1597507) (lf 7379481342685233922078) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 9298023803242437673012) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130745) (lf 16846274670) (lf 16712130745) (lf 16712130745))))) (node (node (node (node (lf 1138821) (lf 2056435) (lf 118760410144836) (lf 1138821)) (node (lf 8486322024707295297670) (lf 819747494782369827) (lf 118760544862278) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 7084369466302363254814) (lf 125907840311429) (lf 125907840311429)) (node (lf 548899) (lf 1135006070466052148) (lf 548899) (lf 548899))) (node (node (lf 13490004103) (lf 3244301) (lf 1044936277747367944) (lf 13490004103)) (node (lf 91277957943849737030778894) (lf 1008905283517022260) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5167996939) (lf 7527082322370501181480) (lf 5167996939) (lf 5167996939)) (node (lf 7047028777) (lf 963875879145553984) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 3227973) (lf 82473304375316) (lf 10134659219)) (node (lf 105015777091735) (lf 109962102161480) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159329734856) (lf 864785692092792876) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773485231) (lf 136347495596110) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1288081172555022350) (lf 3277175) (lf 114360215797796) (lf 1288081172555022350)) (node (lf 499757) (lf 1117015863829921888) (lf 499757) (lf 499757)) (node (lf 2056413) (lf 7527172397661583638574) (lf 2056413) (lf 2056413)) (node (lf 66528440148023) (lf 10403086356) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2483101701) (lf 14093884496544902529118) (lf 1044943975603830854) (lf 2483101701)) (node (lf 128104447385737) (lf 819749701120606252) (lf 8781541999571487998020) (lf 128104447385737)) (node (lf 98531217821735768159698950) (lf 9298023791147809767454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 8265006136212335362102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3020005387) (lf 3359007) (lf 1071975467697684488) (lf 3020005387)) (node (lf 3691405331) (lf 107214598160438) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947084) (lf 9298023796645367906344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742795) (lf 9371954901322555981888) (lf 7315742795) (lf 7315742795))) (node (node (lf 10000416900) (lf 3359055) (lf 134150351650836) (lf 10000416900)) (node (lf 106115288719541) (lf 1008918479804039244) (lf 106115288719541) (lf 106115288719541)) (node (lf 12544308434414017740820) (lf 9150503889449974857772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 202317522337872) (lf 1144037459110920276) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 417827) (lf 3383707) (lf 8560181053094384680996) (lf 417827)) (node (lf 4228309023) (lf 1144052856904466556) (lf 4228309023) (lf 4228309023)) (node (lf 794717) (lf 1008901980485746734) (lf 794717) (lf 794717)) (node (lf 136905775440087) (lf 101166076878884) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13221666949) (lf 16980582625) (lf 127557845606504) (lf 13221666949)) (node (lf 11745452171) (lf 1135014320024813612) (lf 1062968273274765392) (lf 11745452171)) (node (lf 57729259986953) (lf 86867056377886) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1008906378532208694) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794827) (lf 3162411) (lf 14496661516) (lf 43432789794827)) (node (lf 11363716799950764785684) (lf 900825489529700416) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8707854109071898132620) (lf 9298122875837170237480) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 1008916274136907848) (lf 8389501029) (lf 8389501029))) (node (node (lf 100615985488019) (lf 3440987) (lf 1098997066267262996) (lf 100615985488019)) (node (lf 499763) (lf 138549404860494) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 9150593961442522431532) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 1130494775062216712) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517145063557) (lf 878297595452440606) (lf 13289062470) (lf 99517145063557)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 819754093462863924) (lf 6376054863) (lf 6376054863)) (node (lf 2039929) (lf 13288824902) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 828744803935240200) (lf 11208302727)) (node (lf 1062952877763674276) (lf 1116988376039227438) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455598217) (lf 9298167906335885885470) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 7527172407557188288576) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3506487) (lf 972867688995258382) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 1008911876090232867) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 810742496564248620) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 1135019264605536332) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18790662164) (lf 3178857) (lf 1062950677196406806) (lf 18790662164)) (node (lf 2056383) (lf 138546787287107) (lf 2056383) (lf 2056383)) (node (lf 136354476007638) (lf 819750794927980590) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641205941) (lf 698139315498287116) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 56628003266567) (lf 107212987596830) (lf 130855172161606) (lf 56628003266567)) (node (lf 680003) (lf 7895990176750040891422) (lf 680003) (lf 680003)) (node (lf 193520556818512) (lf 9298059832039456702516) (lf 193520556818512) (lf 193520556818512)) (node (lf 16712114409) (lf 16846340214) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347516) (lf 1130531062973005892) (lf 1138823)) (node (lf 57727112241161) (lf 918826693899681832) (lf 1071971072872398928) (lf 57727112241161)) (node (lf 1026930679425286276) (lf 7896026205547059920926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 9298122882434240004148) (lf 1990885) (lf 1990885))) (node (node (lf 13490266249) (lf 3391763) (lf 7674728314962298044424) (lf 13490266249)) (node (lf 105015105872015) (lf 1135006070465789987) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772246155) (lf 7084369471799921393704) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 1144019866924728384) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161207443) (lf 3162439) (lf 828752501322055700) (lf 14161207443)) (node (lf 135802102669463) (lf 109964249694280) (lf 135802102669463) (lf 135802102669463)) (node (lf 102158438002440724053245970) (lf 9298023798844391161900) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 131407344877742) (lf 1135024762163740750) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671546511) (lf 3449251) (lf 130852890460196) (lf 10671546511)) (node (lf 12953559213) (lf 1135030259721961539) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 918829986730311726) (lf 2056415) (lf 2056415)) (node (lf 69826975162455) (lf 882790749048438804) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 1071965571220619334) (lf 4630618117)) (node (lf 1044928033423917192) (lf 900827139401121836) (lf 9076734940747651481668) (lf 1044928033423917192)) (node (lf 127008023044231) (lf 900806792530427934) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 900819986267308086) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167751181) (lf 3490079) (lf 81373255860236) (lf 5167751181)) (node (lf 12148170899) (lf 963870386754863158) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 8265042157312772997160) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 918844280381472840) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3342675) (lf 118759605043220) (lf 1237015)) (node (lf 136902151184567) (lf 10939433038) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426781003799) (lf 963864884029276204) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679219) (lf 9298167937122211463254) (lf 7852679219) (lf 7852679219))) (node (node (lf 1466531) (lf 3506559) (lf 12349390886) (lf 1466531)) (node (lf 8523341855) (lf 7084306415907579953182) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 9150548926545760272430) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421687) (lf 11141341222) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1006706695) (lf 139654890193120) (lf 129756868599916) (lf 1006706695)) (node (lf 1417261) (lf 819750800632234030) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1134993975838097438) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 963870381587464246) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863536647) (lf 3457325) (lf 972891878117212172) (lf 43433863536647)) (node (lf 99517816152213) (lf 918841539252813888) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028331806791) (lf 9371954888128416448552) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389500973) (lf 8265105225299742343240) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171532423) (lf 3375457) (lf 7305649325995941199894) (lf 118208171532423)) (node (lf 516139) (lf 139651063988302) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 9372062976718496792620) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528306044981) (lf 1130512367248523272) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 125905692565637) (lf 864780749256523806) (lf 15839199340) (lf 125905692565637)) (node (lf 175926223028284) (lf 774706002963824670) (lf 175926223028284) (lf 175926223028284)) (node (lf 6375989279) (lf 9371765743541136310324) (lf 6375989279) (lf 6375989279)) (node (lf 206716307161204) (lf 1769627) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 972868788104249352) (lf 13355835527)) (node (lf 1062952877763625100) (lf 1144021519413788718) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668971721) (lf 9372080983420424912926) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 8265042170506912530496) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026924173) (lf 3506491) (lf 91268994875406) (lf 14026924173)) (node (lf 1499191) (lf 1116998271643877440) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 9371756731943835041836) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413527748780) (lf 1117004865827668044) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269907) (lf 3457387) (lf 972891878788300822) (lf 1269907)) (node (lf 1400987) (lf 139646433132611) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 9150404811357684154414) (lf 778333) (lf 778333)) (node (lf 1135043461982863540) (lf 10403020812) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 100617059377319) (lf 1116982328389730334) (lf 130855843250256) (lf 100617059377319)) (node (lf 1728707) (lf 9371729702649489375262) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 7896125296833490157620) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238713) (lf 16846094520) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204363) (lf 16980549869) (lf 1107993270875504708) (lf 1204363)) (node (lf 101716168335525) (lf 92369916166184) (lf 134154915610740) (lf 101716168335525)) (node (lf 56630151028807) (lf 9371765731446508404766) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990887) (lf 9371954894725486215220) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 3473689) (lf 8781532959386884407304) (lf 5033287691)) (node (lf 1071961176664260774) (lf 1144013272338382900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 42336231399437) (lf 9297978760649094119464) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 1135012667535818816) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3556941843) (lf 3293511) (lf 828753600833699860) (lf 3556941843)) (node (lf 135802505322663) (lf 1117002666804314179) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089988771729391762) (lf 7896107278036934131756) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7449976937) (lf 1144037459110920270) (lf 7449976937) (lf 7449976937))) (node (node (lf 1581215) (lf 3375485) (lf 891813892295540772) (lf 1581215)) (node (lf 16980091053) (lf 1144037459110920259) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 9371864819434403758126) (lf 1728667) (lf 1728667)) (node (lf 113038991888536552793096246) (lf 101165472858134) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 9463472261) (lf 17114718399) (lf 118761215713360) (lf 9463472261)) (node (lf 1400875) (lf 107213927071788) (lf 1098997069488488516) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9371846796239801221150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 918834384776822838) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3227941) (lf 6125057699778824273932) (lf 112711552835723)) (node (lf 16308920467) (lf 1116992774085738550) (lf 16308920467) (lf 16308920467)) (node (lf 130306960662733) (lf 963862685006020648) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 9371864833728054919240) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080563207) (lf 3539285) (lf 1098979474081218580) (lf 2080563207)) (node (lf 136901614280873) (lf 117658683621454) (lf 136901614280873) (lf 136901614280873)) (node (lf 12617996332616565440534) (lf 1144008871808450604) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 9372081014206750490710) (lf 16577880275) (lf 16577880275))) (node (node (lf 55528357437477) (lf 13086867491) (lf 14496874534) (lf 55528357437477)) (node (lf 17114341567) (lf 756691604454309918) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 9298167915131978907694) (lf 16980386013) (lf 16980386013)) (node (lf 140204310192311) (lf 1044926383417786406) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543626759) (lf 139654621561024) (lf 135254427000950) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 900815587817930787) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 1116979577060229150) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 8265105215404137693238) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961593105863866925062) (lf 3506479) (lf 828743704826249230) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 107215269249088) (lf 101716973625493) (lf 101716973625493)) (node (lf 43435743043599) (lf 783720898799976492) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 9298167929425630068808) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963857191810515078) (lf 3490145) (lf 108861718052886) (lf 963857191810515078)) (node (lf 1564861) (lf 117660831105108) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 810743595673223214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676557187077582389332) (lf 118756383612936) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8412490009117514285188) (lf 900827138461597726) (lf 108864805060676) (lf 8412490009117514285188)) (node (lf 1581247) (lf 9297933719155262193694) (lf 1581247) (lf 1581247)) (node (lf 17114587351) (lf 864790090139303988) (lf 17114587351) (lf 17114587351)) (node (lf 16712130805) (lf 15838961772) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 114358336749576) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 878307492533633076) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 9297933724652820332584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 918839882334961728) (lf 16577781927) (lf 16577781927))) (node (node (lf 1712269) (lf 3408193) (lf 135249460641806) (lf 1712269)) (node (lf 11437260579116744491030) (lf 1135012667535679552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5436448841) (lf 819749695819005996) (lf 5436448841) (lf 5436448841)) (node (lf 7449960495) (lf 9298122895628379537484) (lf 7449960495) (lf 7449960495))) (node (node (lf 156134677839884) (lf 3457393) (lf 91270471270436) (lf 156134677839884)) (node (lf 1548349) (lf 1117010366271782998) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 7527136368864564609070) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 936833944040112140) (lf 2023543) (lf 2023543))) (node (node (lf 127005875314855) (lf 1134993975838007326) (lf 16376332404) (lf 127005875314855)) (node (lf 46734412128261) (lf 7527082316872943042590) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 9371864822732938641460) (lf 15101272273) (lf 15101272273)) (node (lf 16711884985) (lf 138005085356148) (lf 16711884985) (lf 16711884985)))))) (node (node (node (node (node (lf 548875) (lf 1007723) (lf 936856485035114564) (lf 548875)) (node (lf 8486322024707362447522) (lf 774711505823563816) (lf 118760410644548) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 9150395795362336374814) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 1135006070466002996) (lf 843843) (lf 843843))) (node (node (lf 4899282953) (lf 3326217) (lf 891813890416492552) (lf 4899282953)) (node (lf 11142328842320922066958) (lf 107214463991860) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1663051) (lf 9297942731852075089960) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 9298077853035035983936) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3422724115) (lf 3547567) (lf 1044953870336065550) (lf 3422724115)) (node (lf 101717107957927) (lf 918844280247222307) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 7379562415175108132908) (lf 14027432137) (lf 14027432137)) (node (lf 7449731119) (lf 9372081008709192351820) (lf 7449731119) (lf 7449731119))) (node (node (lf 1302559) (lf 3309941) (lf 12349374500) (lf 1302559)) (node (lf 4094074925) (lf 1144031964036055126) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 9150449847353957941294) (lf 1827037) (lf 1827037)) (node (lf 69827109511223) (lf 747682759824424974) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1089541) (lf 16980353213) (lf 118760544624710) (lf 1089541)) (node (lf 128104447402121) (lf 1144006675268616232) (lf 972886384317087812) (lf 128104447402121)) (node (lf 98530627489893313900199942) (lf 7896071241543333707806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925283) (lf 864791189248278582) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3473693) (lf 972891877848776712) (lf 13624500363)) (node (lf 1466419) (lf 900819991971561526) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 7896071247040891846696) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129196200) (lf 9371909865326282195008) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3556941829) (lf 3391821) (lf 127553281785876) (lf 3556941829)) (node (lf 9076626847213796245654) (lf 112161125466188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879364) (lf 918828887621337132) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 202317522370664) (lf 1144031961552699476) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 303139) (lf 3506557) (lf 8560172045895129923620) (lf 303139)) (node (lf 4362592287) (lf 1144050653250650179) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1135002771931119662) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672231) (lf 11007123492) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 11074117765) (lf 17114800353) (lf 1071971070926241872) (lf 11074117765)) (node (lf 11745468587) (lf 1008900885470511148) (lf 1071975471858434118) (lf 11745468587)) (node (lf 40136939708425) (lf 9150503881753393463326) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 9371864823832450269238) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 3309863) (lf 9076536751577721241612) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1144014369366499382) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 1134999473396285480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742765) (lf 1135017065582280776) (lf 7315742765) (lf 7315742765))) (node (node (lf 5838921751) (lf 3539287) (lf 9002947938064399990804) (lf 5838921751)) (node (lf 1116998273120780456) (lf 123158389325902) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804653084887) (lf 8265105209906579554348) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727597867123) (lf 1269883) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99517413531813) (lf 756694358199435294) (lf 972891879862042662) (lf 99517413531813)) (node (lf 17114325167) (lf 6420241643651337650206) (lf 17114325167) (lf 17114325167)) (node (lf 6510338127) (lf 7084369478396991160372) (lf 6510338127) (lf 6510338127)) (node (lf 9150697582724241866934) (lf 2056376) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 81372987424776) (lf 4765048839)) (node (lf 130304812884133) (lf 963865988708352046) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 9298122870339612098590) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 9371954895824997842998) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 3424565) (lf 828752500919402510) (lf 11745222791)) (node (lf 134702322458773) (lf 963875884313002048) (lf 134702322458773) (lf 134702322458773)) (node (lf 100948774286038799349235726) (lf 7084360466799689891884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 963882476215320652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675913) (lf 3260771) (lf 130851950936086) (lf 1543675913)) (node (lf 1564851) (lf 136350381572180) (lf 1564851) (lf 1564851)) (node (lf 136903762043081) (lf 9371756733043346669614) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576181) (lf 1130537656016338952) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 56628003282983) (lf 86867056025630) (lf 114362497499206) (lf 56628003282983)) (node (lf 565315) (lf 7527055295275178770462) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 9371810779537410097204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775456473) (lf 16375832692) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1204357) (lf 2056427) (lf 138003206406212) (lf 1204357)) (node (lf 1384489) (lf 864783498371137576) (lf 1044943977549987910) (lf 1384489)) (node (lf 1026932878649893058) (lf 7379517371482252951582) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 1144013269855010868) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3162383) (lf 1062950676256882696) (lf 110512261111943)) (node (lf 96218744414351) (lf 1008905279020490804) (lf 96218744414351) (lf 96218744414351)) (node (lf 99740291179273090748661770) (lf 810740297540993064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751456828358694338600) (lf 1008911876090347584) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 3260741) (lf 828744804740546580) (lf 12013707411)) (node (lf 135802505339063) (lf 109956397858883) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 7896071249239915102252) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 138546787287118) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1288081174635470870) (lf 3342711) (lf 14496858148) (lf 1288081174635470870)) (node (lf 8389107757) (lf 1117015860944044099) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 900815588220796974) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 101165472841748) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630585349) (lf 14093884496544902529086) (lf 1044943973456347206) (lf 4630585349)) (node (lf 128105521160329) (lf 864785697394393132) (lf 972891881875308612) (lf 128105521160329)) (node (lf 127008023060679) (lf 9371810767442782191646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 9150449851752004452406) (lf 1876069) (lf 1876069))) (node (node (lf 5167489035) (lf 3408159) (lf 1098997065461956616) (lf 5167489035)) (node (lf 7717969971) (lf 100066497560630) (lf 7717969971) (lf 7717969971)) (node (lf 114912724082885) (lf 9371810772940340330536) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 9298276011418640646208) (lf 7449960491) (lf 7449960491))) (node (node (lf 12080816274) (lf 3457359) (lf 135249863294996) (lf 12080816274)) (node (lf 101717107974313) (lf 1117004870861127756) (lf 101717107974313) (lf 101717107974313)) (node (lf 12544308438262509764628) (lf 9298077842039919706156) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 202317388120144) (lf 1144050653250650196) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1351843) (lf 3408255) (lf 1044953871812460580) (lf 1351843)) (node (lf 8523341879) (lf 6346436652957855711262) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1116988373153251374) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 138001058660388) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13221798021) (lf 16980582593) (lf 127557845344360) (lf 13221798021)) (node (lf 15772016811) (lf 1144008874291871788) (lf 1099005866923688040) (lf 15772016811)) (node (lf 57729796874309) (lf 963857187447881758) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1116992771199713334) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863536651) (lf 3260715) (lf 129751768203276) (lf 43433863536651)) (node (lf 11363716799950764670996) (lf 900825483422752832) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8707854107422429315212) (lf 9371909852132142661672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 1117002666804412488) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 3473755) (lf 90170020102166) (lf 118208171532435)) (node (lf 499755) (lf 138546787237955) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 9298167914032467279916) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867109) (lf 10402988040) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 125906229469349) (lf 810737553727979550) (lf 13960151120) (lf 125906229469349)) (node (lf 175926223028284) (lf 7379472335485979164702) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 7896026217641687826484) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 16845946950) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 90169080578056) (lf 13355786375)) (node (lf 1062944631225090188) (lf 1135014320159031342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 9371954882630858309662) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 900825483825446976) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3359035) (lf 8560027918612425900046) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 1008911880586788928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535523156041) (lf 7896017206044386557996) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598572) (lf 1144026463994495052) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 18790662152) (lf 3211625) (lf 1071957876451164182) (lf 18790662152)) (node (lf 1466539) (lf 138551552344148) (lf 1466539) (lf 1466539)) (node (lf 136354006221000) (lf 819750795330633774) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664461493) (lf 698140415009931276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811084653856798556166) (lf 963859941058854942) (lf 14497218640) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 8264925058224903012382) (lf 1614019) (lf 1614019)) (node (lf 193520556802128) (lf 9371846808334429126708) (lf 193520556802128) (lf 193520556802128)) (node (lf 16712114393) (lf 114361558589520) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 1204359) (lf 14020088513050675216444) (lf 1071964473856475204) (lf 1204359)) (node (lf 57727112224777) (lf 918841537642201128) (lf 127557845844072) (lf 57727112224777)) (node (lf 1026932878448541828) (lf 8264961087021922041886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 9371909858729212428340) (lf 1876163) (lf 1876163))) (node (node (lf 900812293645844612) (lf 3375385) (lf 972885280778911752) (lf 900812293645844612)) (node (lf 131404458746023) (lf 1135006073083625524) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 819747496795750440) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835899593) (lf 963875879145603136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 7305649324896429572116) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1008916274136809507) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 9371810775139363586092) (lf 16309215443) (lf 16309215443)) (node (lf 139654017663150) (lf 1144031961552699470) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12819095703) (lf 3539321) (lf 134151425392676) (lf 12819095703)) (node (lf 16980123837) (lf 1135030264486920288) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 8265060175009817395246) (lf 1826971) (lf 1826971)) (node (lf 69826975031351) (lf 738675561106538518) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 17114783983) (lf 1098987168984891462) (lf 2483200005)) (node (lf 8560118005452542083208) (lf 918828892922937388) (lf 1044953873959944260) (lf 8560118005452542083208)) (node (lf 1035945575462789314) (lf 8265042151815214858270) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 900819986669961270) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 3522847) (lf 828743704692031500) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 1008906383028650038) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 9371846801737359360040) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 8265060189303468556360) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080563219) (lf 3375445) (lf 1044936278552674324) (lf 2080563219)) (node (lf 136901614297257) (lf 5637783619) (lf 136901614297257) (lf 136901614297257)) (node (lf 65427317907527) (lf 1008900880974069804) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986896979) (lf 9371954913417183887446) (lf 7986896979) (lf 7986896979))) (node (node (lf 1351717) (lf 3539327) (lf 107763280150566) (lf 1351717)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 761933) (lf 9298122879135705120814) (lf 761933) (lf 761933)) (node (lf 135805995245751) (lf 16845684774) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1543577607) (lf 139654890193088) (lf 130856380489838) (lf 1543577607)) (node (lf 24741897609229) (lf 864786790262095907) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532530700077023300) (lf 1144001175227056158) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9003074085041038983332) (lf 1008906378532257846) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863667727) (lf 3359023) (lf 1044953870201847820) (lf 43433863667727)) (node (lf 134702322573477) (lf 105558351282211) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523106831) (lf 6715398563727063498796) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 9150548940839411433544) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782210711) (lf 3408225) (lf 8560027923010472411158) (lf 118209782210711)) (node (lf 1007679) (lf 117653516222499) (lf 1007679) (lf 1007679)) (node (lf 135804116066455) (lf 9372080991117006307372) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 936833943771676680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125906229436549) (lf 864777994370547742) (lf 15973417070) (lf 125906229436549)) (node (lf 21475369022) (lf 7895981169550786134046) (lf 21475369022) (lf 21475369022)) (node (lf 8523603999) (lf 7379562419573154644020) (lf 8523603999) (lf 8523603999)) (node (lf 1693419988264583272) (lf 2056408) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 12349145096) (lf 11208417415)) (node (lf 1433647) (lf 819754099167117364) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 7084324435803647606824) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 9150485886046581620800) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171593) (lf 3522875) (lf 12349194254) (lf 1171593)) (node (lf 30239992635415) (lf 1116998268757762112) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465225) (lf 7084369473998944649260) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 1135019264605585484) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 3285391) (lf 1044953870872936470) (lf 1269899)) (node (lf 2056363) (lf 139651063988308) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 9297978763947629002798) (lf 761939) (lf 761939)) (node (lf 1117027414004498612) (lf 16845471756) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 96218610196615) (lf 1116979577060089886) (lf 15571026024) (lf 96218610196615)) (node (lf 1613893) (lf 6715425577628246376478) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 8265060178308352278580) (lf 15101305041) (lf 15101305041)) (node (lf 136905641107641) (lf 129754721378412) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1597579) (lf 16980549853) (lf 1107993268728021060) (lf 1597579)) (node (lf 92919941079177) (lf 1008898681950502947) (lf 135254427238518) (lf 92919941079177)) (node (lf 56630687948871) (lf 7379562407478526738462) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 9298276004821570879540) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3522841) (lf 7674737322161552801800) (lf 9597722763)) (node (lf 1071952929991475342) (lf 1144013269854871604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551710733) (lf 9371765736944066543656) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425608) (lf 1144019866924777536) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 172037) (lf 3342663) (lf 12349243412) (lf 172037)) (node (lf 135801968320663) (lf 1135017065582231619) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 8265042159511796252716) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449976913) (lf 1144050653250650190) (lf 7449976913) (lf 7449976913))) (node (node (lf 1843359) (lf 3391869) (lf 118759605174308) (lf 1843359)) (node (lf 1135012671898681516) (lf 1144037463741677664) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056395) (lf 95663149400110) (lf 2056395) (lf 2056395)) (node (lf 113039213249465437307715638) (lf 138001058545686) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 10000343173) (lf 9408965512754617893054) (lf 118761215451216) (lf 10000343173)) (node (lf 3154485291) (lf 94568939421740) (lf 972891882009526342) (lf 3154485291)) (node (lf 1035945575395639430) (lf 918821190637289502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 918834385179476022) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988677) (lf 3309861) (lf 90169349013516) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 1135007172595253302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323533) (lf 1008898681950814248) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 109956800561224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 3359063) (lf 7674728321559367811092) (lf 3691241495)) (node (lf 136902151184553) (lf 117653516173379) (lf 136902151184553) (lf 136902151184553)) (node (lf 12618104422856248672278) (lf 963864884029325356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 9298276029010826690656) (lf 16577880243) (lf 16577880243))) (node (node (lf 88253503491431971867082756) (lf 13086916643) (lf 127554489745446) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 7895963155152276619294) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 9371954891426951331886) (lf 16980353229) (lf 16980353229)) (node (lf 135805189939383) (lf 1071947981182058534) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617368583) (lf 138555109933248) (lf 135254426738806) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 95662746484771) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 1134993975838146590) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 9298122883533751631926) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961593105864873598982) (lf 3277107) (lf 6051207674188580175886) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 105558753935395) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028197556239) (lf 8264925065921484406828) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639757) (lf 9371954905720602493000) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386419851410) (lf 3514795) (lf 114359276273686) (lf 963870386419851410)) (node (lf 1548467) (lf 123151745450019) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 810743596075876398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 112434676557187077582389300) (lf 138003205914632) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8412526037914533249156) (lf 918821190502735902) (lf 114362363281476) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 9371720695450234617886) (lf 12953559225) (lf 12953559225)) (node (lf 14967038111) (lf 7896071253637961613364) (lf 14967038111) (lf 14967038111)) (node (lf 136905775554793) (lf 16846258284) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1122313) (lf 3178761) (lf 14496628744) (lf 1122313)) (node (lf 61026049777679) (lf 918841538447507508) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 9371720700947792756776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 918839882737614912) (lf 15503777959) (lf 15503777959))) (node (node (lf 1712265) (lf 3440961) (lf 8560172033800502018062) (lf 1712265)) (node (lf 11437512784544503578662) (lf 1135014321366990912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510223437) (lf 7896026213243641315372) (lf 6510223437) (lf 6510223437)) (node (lf 7449927759) (lf 9371909871923351961676) (lf 7449927759) (lf 7449927759))) (node (node (lf 156136825323532) (lf 3482023) (lf 7231871364596804927524) (lf 156136825323532)) (node (lf 4362575925) (lf 1117010368419266646) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 864786791201767470) (lf 778315) (lf 778315)) (node (lf 69827109511283) (lf 118757658820620) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 100617059360903) (lf 1135014319085289502) (lf 16510550134) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 810734799580200990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843417) (lf 98961684283444) (lf 1843417) (lf 1843417)) (node (lf 136904835801273) (lf 135252279517302) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2072827) (lf 1130517868833275972) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 783718705078321192) (lf 1044942878038360132) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 9297969747952281223198) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 1144013269854961716) (lf 876611) (lf 876611))) (node (node (lf 9740205152082650513412) (lf 3178765) (lf 936849886690279432) (lf 9740205152082650513412)) (node (lf 11142328850567594852366) (lf 963869287243235380) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302231115) (lf 9371729708147047514152) (lf 5302231115) (lf 5302231115)) (node (lf 8121032777) (lf 9371864829330008408128) (lf 8121032777) (lf 8121032777))) (node (node (lf 5570207763) (lf 3178821) (lf 1062968268845580302) (lf 5570207763)) (node (lf 135802102669491) (lf 918844288233209928) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206733) (lf 7527136367765052981292) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324303) (lf 117653516222542) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 34636696838159) (lf 3211639) (lf 107763145932836) (lf 34636696838159)) (node (lf 499765) (lf 1144031961552699459) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 9298023799943902789678) (lf 1810643) (lf 1810643)) (node (lf 66528440279127) (lf 10403037198) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 872488965) (lf 9335178535360133824700) (lf 118760544362566) (lf 872488965)) (node (lf 101716168319113) (lf 810742501865848876) (lf 8560181070686570725444) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 8265006123018195828766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 864791189650931766) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 8560226073697495678984) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 100060793061411) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 8265006128515753967656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020815994978472) (lf 9150593972437638709312) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5704687637) (lf 3457357) (lf 129752305074196) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 112163272949836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544200348022960848916) (lf 7896125292435443646508) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1657385143260479568) (lf 1117015860944044116) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 319523) (lf 3539325) (lf 9076680879959936892964) (lf 319523)) (node (lf 8523358271) (lf 1144052854756982908) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 1144009971320078382) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672215) (lf 11006861348) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13221601413) (lf 17114800321) (lf 1130534362313244752) (lf 13221601413)) (node (lf 11611234443) (lf 1008913530458210348) (lf 8707908146763358076998) (lf 11611234443)) (node (lf 57729796874311) (lf 9298077834343338311710) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 100061195911222) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3326247) (lf 91268860657676) (lf 1171471)) (node (lf 11363464594523139899412) (lf 1144021519950659638) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8117504253868195217548) (lf 1144006672785244200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478797) (lf 1144024264971239496) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371475) (lf 3359067) (lf 1044953870738718740) (lf 47830836371475)) (node (lf 1116998273120764072) (lf 136347495546947) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 135804250415303) (lf 9298122878036193493036) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306159701) (lf 1130481580922486792) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95119098552453) (lf 774708756708950046) (lf 1044953871946678310) (lf 95119098552453)) (node (lf 17114325151) (lf 6641602572536254922782) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 7379517383576880857140) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 13154607172) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 828743704423596040) (lf 9597689991)) (node (lf 130303739076749) (lf 1008901984982138926) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013061) (lf 9371909846634584522782) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 9298276005921082507318) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745353871) (lf 3359031) (lf 7231862345302922264590) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 963875879145463872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465358) (lf 7527082324569524437036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 1008918473160114252) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 153933104447496) (lf 3309923) (lf 936849887629803542) (lf 153933104447496)) (node (lf 1564843) (lf 136347495596099) (lf 1564843) (lf 1564843)) (node (lf 136904298930377) (lf 7084369475098456277038) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028069) (lf 1130538755527983112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 30239724199943) (lf 89620801552414) (lf 14497136710) (lf 30239724199943)) (node (lf 581699) (lf 783713201815928862) (lf 581699) (lf 581699)) (node (lf 193520556818524) (lf 7527172400960118521908) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775456441) (lf 16846323828) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1044942876092203076) (lf 1335429)) (node (lf 22542605918217) (lf 878307491728326696) (lf 118761215950928) (lf 22542605918217)) (node (lf 918844288368394372) (lf 7527091324072197799966) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 8265105214304626065460) (lf 1892581) (lf 1892581))) (node (node (lf 11342520453) (lf 3211535) (lf 1071957875511640072) (lf 11342520453)) (node (lf 131403384971431) (lf 1008913530995081268) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 8264952085320225423400) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 1116998268757852224) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3293509) (lf 6125057704176870785044) (lf 14161191059)) (node (lf 101717107859607) (lf 109964249645128) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 8265006130714777223212) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663206) (lf 139646433132622) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1288081174635470862) (lf 3375481) (lf 127554355527716) (lf 1288081174635470862)) (node (lf 1024061) (lf 1117015865977405536) (lf 1024061) (lf 1024061)) (node (lf 1827027) (lf 8265042160611307880494) (lf 1827027) (lf 1827027)) (node (lf 69826975260727) (lf 101165002874900) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409392645) (lf 14093884496544902398014) (lf 1130531063107223622) (lf 1409392645)) (node (lf 828755251310133384) (lf 878307491996762156) (lf 8560226106682844512324) (lf 828755251310133384)) (node (lf 118210990497927) (lf 7527172388865490616350) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 9298023804341949300790) (lf 7852597349) (lf 7852597349))) (node (node (lf 3020005381) (lf 3440927) (lf 1108004264716713992) (lf 3020005381)) (node (lf 92487031301390908245950482) (lf 100061195821110) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886871749) (lf 7527172394363048755240) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261412394) (lf 9372062987713613070400) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 98966046916740) (lf 3178833) (lf 882806691967041556) (lf 98966046916740)) (node (lf 136901614297269) (lf 1135019269370642508) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 9371864818334892130348) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1144052852273938516) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 3441023) (lf 1098997067341004836) (lf 1368227)) (node (lf 4228243487) (lf 6420223629252828135454) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1135002771931168814) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 882795697320525860) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 7231862348606289805445) (lf 16980385985) (lf 138004280311912) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 1144021519279570988) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 1008893184392675358) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1135007169977630774) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 3375405) (lf 972885281047347212) (lf 25840603750407)) (node (lf 101716973740197) (lf 900827140743299136) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 9150593959243499175976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 1135017065582329928) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145171) (lf 3490139) (lf 828752501456273430) (lf 118209782145171)) (node (lf 1007677) (lf 138551552344142) (lf 1007677) (lf 1007677)) (node (lf 118211661586583) (lf 9371954890327439704108) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867093) (lf 16845438984) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517413499013) (lf 819744752982736926) (lf 1769656) (lf 99517413499013)) (node (lf 175926223028284) (lf 7527046288075924013086) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 8264961099116549947444) (lf 6376054815) (lf 6376054815)) (node (lf 1693419988264583272) (lf 13959913552) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 972867688592605192) (lf 10134610055)) (node (lf 1062952877763674252) (lf 1144009971319816227) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502109321) (lf 9298275992726942973982) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 900825484228100160) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722761) (lf 3391803) (lf 9002749776382260445198) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 1008911876090257472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412365) (lf 8264952087519248678956) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 963882476215369804) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 18790645768) (lf 3309929) (lf 1107986673470193686) (lf 18790645768)) (node (lf 1466523) (lf 139646433132579) (lf 1466523) (lf 1466523)) (node (lf 1117015867454570696) (lf 7896026214343152943150) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1135043461982863588) (lf 738675560435449868) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88859811120682653817520134) (lf 1008893184392585246) (lf 127557308317776) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 9150368773764572102686) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 918833285265195060) (lf 15101321425) (lf 15101321425)) (node (lf 16712114361) (lf 138002669437008) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1335431) (lf 14020088513050138345532) (lf 1098986069473263684) (lf 1335431)) (node (lf 1333122667058085924) (lf 92369916117032) (lf 129756869099628) (lf 1333122667058085924)) (node (lf 1630279) (lf 9150404802561591132190) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 9150593965840568942644) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3408153) (lf 8560172030501967134728) (lf 1006739467)) (node (lf 131403384938639) (lf 1135006070465912884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 7896026211044618059816) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 1008911876090396736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3227975) (lf 972867689397911572) (lf 1220629)) (node (lf 135801968418983) (lf 1008916278633300040) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 7527172396562072010796) (lf 14430134419) (lf 14430134419)) (node (lf 139654017630382) (lf 1117015860944044110) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12819095695) (lf 3187075) (lf 135250937036836) (lf 12819095695)) (node (lf 12685058221) (lf 1144037459110920227) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 9150503890549486485550) (lf 1728715) (lf 1728715)) (node (lf 65427854778423) (lf 10403102742) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 4630683653) (lf 17114783967) (lf 1107994370387132486) (lf 4630683653)) (node (lf 1044936279962468488) (lf 918841537910636588) (lf 1062968272469459012) (lf 1044936279962468488)) (node (lf 963880284776317062) (lf 9150485867354883948574) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 8265042165009354391606) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988683) (lf 3178789) (lf 7231790286609372577804) (lf 11610988683)) (node (lf 12282388627) (lf 1008906378532118582) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 8265060171711282511912) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 9150503904843137646664) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691175955) (lf 3391829) (lf 1062950677062189076) (lf 3691175955)) (node (lf 106115288703145) (lf 13086916686) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426780905495) (lf 1116987273641574444) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 9298276023513268551766) (lf 16577896691) (lf 16577896691))) (node (node (lf 29140078370853) (lf 95668450910254) (lf 108862791794726) (lf 29140078370853)) (node (lf 12953575599) (lf 7527028273677414498334) (lf 12953575599) (lf 12953575599)) (node (lf 1024093) (lf 9371909855430677545006) (lf 1024093) (lf 1024093)) (node (lf 140204310323415) (lf 101166211096614) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2617319431) (lf 1144052860462039232) (lf 130856380227694) (lf 2617319431)) (node (lf 59926403964941) (lf 864786796906020910) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 963857187447930910) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1135007169977679926) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3408175) (lf 1062968268711362572) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 105564055650368) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232238784527) (lf 7084333445201925619756) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792429645) (lf 9371909869724328706120) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118209782145159) (lf 3440993) (lf 91269531746326) (lf 118209782145159)) (node (lf 417835) (lf 117658683621460) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 7084360467899201519662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329300533) (lf 1130517864806744072) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6641602578041397330052) (lf 878307491057238046) (lf 16376070260) (lf 6641602578041397330052)) (node (lf 21475369020) (lf 8264916051025648255006) (lf 21475369020) (lf 21475369020)) (node (lf 15101321431) (lf 7527136372163099492404) (lf 15101321431) (lf 15101321431)) (node (lf 206716307161192) (lf 15570526312) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 107761266884616) (lf 13355901063)) (node (lf 25841409253391) (lf 864790088797028387) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 7379472340983537303592) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 9298059838636526469184) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712271) (lf 3350935) (lf 127552879132686) (lf 1712271)) (node (lf 65424633258023) (lf 1116999922857476160) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223439) (lf 7527091331768779194412) (lf 6510223439) (lf 6510223439)) (node (lf 8523735147) (lf 1144026463994544204) (lf 8523735147) (lf 8523735147))) (node (node (lf 4093812749) (lf 3375473) (lf 1062968269382451222) (lf 4093812749)) (node (lf 2056347) (lf 1008923970718318659) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 9371765740242601426990) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 101165472776204) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 127005338443943) (lf 1134993975837745182) (lf 15839461484) (lf 127005338443943)) (node (lf 46734412161093) (lf 7084360459103108497438) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 9150503893848021368884) (lf 1843421) (lf 1843421)) (node (lf 16712016089) (lf 130854233006190) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1335443) (lf 16980549821) (lf 936857584546742342) (lf 1335443)) (node (lf 128104447402149) (lf 1008898686447255592) (lf 1099005864776204392) (lf 128104447402149)) (node (lf 47834057990151) (lf 7527136360068471586846) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 9372080995515052818484) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3375389) (lf 972886380290555912) (lf 11476770955)) (node (lf 1071961176664260750) (lf 1144021519816441908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 7527136365566029725736) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425576) (lf 8265105220901695832128) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 434197) (lf 3424585) (lf 108861583835156) (lf 434197)) (node (lf 7010591510958326464662) (lf 1135017070347386952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158293) (lf 9298059827641410191404) (lf 64327135158293) (lf 64327135158293)) (node (lf 7449944145) (lf 1144052852273938510) (lf 7449944145) (lf 7449944145))) (node (node (lf 1843393) (lf 3416479) (lf 1044936279626416164) (lf 1843393)) (node (lf 1564735) (lf 1135043456478969976) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 963865983540903982) (lf 1663131) (lf 1663131)) (node (lf 140204444672243) (lf 891797948437413910) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11074084997) (lf 17114833145) (lf 138003206504528) (lf 11074084997)) (node (lf 3154468875) (lf 107213927120940) (lf 8560226107782356140102) (lf 3154468875)) (node (lf 1646665) (lf 918821191039942686) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 7896125297933001785398) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758472325) (lf 3326245) (lf 828752500785184780) (lf 13758472325)) (node (lf 1482805) (lf 1135007169977540662) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 1144006672785195048) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 963880277192065096) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 3408215) (lf 972885281584218132) (lf 5838725143)) (node (lf 864792845495992488) (lf 117660831105102) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12618104422856248573974) (lf 1008900880974118956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16309182643) (lf 9372063005305799114848) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274378863047984037892) (lf 117660831105059) (lf 129753513033766) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 8264898036627138740254) (lf 12819292319) (lf 12819292319)) (node (lf 138553499295948) (lf 9298276001523035996206) (lf 138553499295948) (lf 138553499295948)) (node (lf 9372063017957968363734) (lf 1107976778201088038) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 1130533264412213352) (lf 4764852231)) (node (lf 95119232770189) (lf 95668451000366) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013063) (lf 1144001175227105310) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 9371909859828724056118) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3309875) (lf 82472901722126) (lf 10671480971)) (node (lf 134702591025301) (lf 105564055699520) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232104501263) (lf 9150368781461153497132) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639725) (lf 9372062992111659581512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870385950048390) (lf 3539297) (lf 14496743446) (lf 963870385950048390)) (node (lf 1548459) (lf 123156241842260) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 7896017207143898185774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 112434528969722038816768052) (lf 1130531058946473992) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8412526040113556504708) (lf 918841536971112478) (lf 14497120324) (lf 8412526040113556504708)) (node (lf 1581245) (lf 6641611579735509680158) (lf 1581245) (lf 1581245)) (node (lf 17114587295) (lf 8265006135112823734324) (lf 17114587295) (lf 17114587295)) (node (lf 16712130793) (lf 15973179502) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2751537159) (lf 3211529) (lf 127552476479496) (lf 2751537159)) (node (lf 61027123585039) (lf 98961281417251) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262138234951729288) (lf 7084333443002902364200) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 7896125303430559924288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114358739894408) (lf 3473729) (lf 8707745986390446866446) (lf 114358739894408)) (node (lf 11437512784544503578646) (lf 1144019869408149568) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223433) (lf 8264961094718503436332) (lf 6510223433) (lf 6510223433)) (node (lf 7449927727) (lf 9150593979034708475980) (lf 7449927727) (lf 7449927727))) (node (node (lf 156136825651220) (lf 3178869) (lf 7305658340891777351716) (lf 156136825651220)) (node (lf 4362575917) (lf 1135024764781297750) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 864786791604420654) (lf 1007711) (lf 1007711)) (node (lf 66528440377399) (lf 1044920335097200652) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 127005875364007) (lf 1144003926154002462) (lf 129757942218856) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 810734799982854174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843409) (lf 963869282075787316) (lf 1843409) (lf 1843409)) (node (lf 9187586568371679461560) (lf 891820488761327684) (lf 9187586568371679461560) (lf 9187586568371679461560)))))))
set_option maxRecDepth 524288 in
private def p40266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a4179852f0f894f2648d93bb03d94f1e080815ea78b010c9a353c38a6e4f06397879aa77f002400a812aa77b4b4448a53bb92a223129dcc59109894ede339883526f2188438c53b58dda4ece310876e8b1f208c1bc455f832605722aec55d0b1e157a9d8c07925e94ebe39b864f0c554eb6327935c92070fb4481498785f2261a9d5c6650a6e10a29d4c95111054e9e0348094864f19e4036843a864b0c941b28326a74b190c3f886a2a747190c3f986a293131dbc15a86f2930f069c4c34891931222429d0c54908754e7e006800902b14b3e004815a930f197c03081ee886b0fbc21a42f180e610e2176c2f106ba0bb23ccd26503191de603c92ce82c318343cc89631332261a0aec161002a05723b9c1ad008a075a379c7790c261dca378c6f30c221bc29cec5030b72133a9cdc9a311a725f446953998cba1a329cbc23d050d4e5632981dea7270ef418f53918c52008a9c7c10b02b54e36307938b8c221c4293ac287100649d29c4c64b257506fe0d2803104b206fa9c3c10b025d4e16404880710ad1f1e39b87748f871f0c30d87c6a70747c48f9871b23dd26761ac899d13354e060d7820b8cf6082a9bfc3b725cd4df61f685b9082923d64da8359120a23d29bdc2ff135e23a64c988e8a6f319cc41a87c0a6ef06c41238022a6c701649b15375802e18aa9b9c669084f0f9c213537187ce0194214498392ea260a9b7c2b106f14db61b0837304d14dae025812aa6d306bc33b862aa6cf230443e48b991724d964cc887e925f4d44497536387ce109c489c0871226265c43e536188a6111c7a9535f848a0a6249cc993127149ce4009272a6bb0fb4237804108254d6e315880b0e7616829acc46d0d394d5e335869ea6ab0d6447c899d935623b2438c99d10e24d4e4aa85e6a16f0e8c1e8499187020f42439c87313210ffe1f283fe807300c401c90b688470f9c2115351932e244a9a7c58d0b3e131a9a6c1a5037d204e40088128e73202c39c534b87ca18c422683fea693222c45d47398e7216829a3c10b02554d161d5813d03194d0e1d780d5031d4c661d19318a683200c3c1882aa67f0e3436d8816a67b17a499dc3d32673256c4ae8900a66f16942f153358b661b4493941318a7a2504457412d825a00340985333835a00fc32882dd044e0772432c04b081d218e003886510c510f603b843ca66317a4418932fa4c6254a996c9571133264c44c443d87de155433c843ca6570f1441e53298c8a1032993c1af061e088c10453258c6606fa964c3ef25914c8e40f8378a643151c21d531f8c861a7a98ec2b906f14c6e1588320a6330e0c1e9531787320e6c0ef53158216057a41ec80910794c4e1f681ad009a008a4c2c24504d121ae4358984a623194c0268410a61f2544487530d933222e2985c66f26114b262a4845f087522fe086837890df21bc45f40a782ea029a455d2c9115510de1f78436a6130fbc21c530790362172982c6750cfa0a6a980c1af26014bd61f792f4a607071c0115301841219c433e847ea5ff17242e98d34a5d74bac45552fd8dea0a7a93bc875116121ee43d88aa90232004408492da4ee24b297dc6b10e1d4be61f09158a5ef202410586770cf620f297ac67d08714bce33d8208a5e306bc10552ef82220562976c10b02b124ae49592eb9356254a974c6210ee14b9e122829e89cb17142d584e525cb21ec49552e387de10f2970d2cb0bd14b7e1f7867d08794b760d7867d04154b6e2dc8503098d4b664228847107e3aa2445c98911154b5e4d5892aa5ab1cdc3b752d38b72131a968c99912114b3e33e8208927b26ac49e52cd9142255243ac875125923464cf88d090f721ec4a985e8a59749bc4aa52c99356266a4a1c95d128525064398940a58f243c4a888bca58b16f426652c387264a7a960c69b09054afe472899311454af63a8838910294aee35886eca57326a439452b791ca264c4d052b58ce61c3a959c24505351a9e336869c8d4b1a9430786a6a563186c310870ea55f183c308870ea55b21dc4d252ab81521afc94f52a98ce61f024d4c9a9135625da953d2870da6268c394897b90ea25ea943c38b250d4a96931899aa547200c2e8870110554a5e1c39296a54306c40d98378a53f0914137525d90061c0492e529d8922168294dc80707361ba441352998d121caa93cc80124f14a5e40085b70ea2205294ac8fb1143267c4505293a4fe0f3a465c397048a071494884bd04d5218643088cb04854a460e2928f872e09a2471c99f11c54a361f883f30b414a2e287853ca5130b3c9415271a4e21cb2943c5b70da6205a942c2b1250709141cb8378a50316dc0bf527fa4de23ea93ec87b127a14f293dc2a705fd49e62db88149207193c20948c1932e230238bd25907a91c5638a86190e2d21e643c890292c321844b0860ca4eb49d4418527792fa26c293ac9b111b325f446c48d593562352939c729102e49c64bc926f933e2672934c80324d149b647c926b935622aa934c5d30e020ecc4189267831e49964d988b392ba22ca931c9ab13514986054826ea4bf0e5c135525d874e1744418925b87a649664d489ab11f1229e2e285c918a121de43b88a687af13dc2e285e887ab0f5c1a483d4a4af16ac1c0817ea4ab17241d2818ca4a71c1439545ed891e13122f5c5ed0ae617aa928c3a107a9493e27b84fd1dd1) (ReplayFast.packedGroup 6 0xffc300842684f74384006806902b601744cf819d0ad246a20bbc06900ba267c870804123164eac953405da1c20034034918b281e056c0af8b0900ba0c3c87284d5233501760c2803d00760104012918b21c6135426884d723563ec486091a1222a45fc04b83e52682069c02e890710be2234083810501ae05e40bb827704f6508a584d0e300d24384006815f02b60614a07918b008200ec8d2803d004a2c24586910f061e466c85f91992226467c02f943aa21f462402f9439217645f488791832877025c9a0811910be241aa1cc05f279e245c44880d9012e42f28d2c069234950de04790e0a86b42ec250917ca81f01a421b51a5886e46948d5844d2341438603490e1012a4f261169184a1c301a404a8069086e462c9e480f921c24f9e1109184a1c343848c484d521c54f5647c83d0a79301a421b93c7a792462a870c20d231245ec87093bb22220bcc98a50e1a1c20f9c871917b217a069c01c93bb012e00bc48e82f3278e21b29e5c65d084d4f268c48447231d4eee01c93afa7764dca9d5c5fd26b31fdc2b7534189424d2a8d2c4470882469299fc64b08214cd601788628fe31a5c3f287f10e8218aa992d2b128154bde937894aa57b19dc10352a7a35211048d152878fee25324d5c2f302b910ee33e843a933f19bc21d499980ca4f2a4cbc5ab0bcd264e946940e9317200499a497d90024a9a4bac661279125ce0d792f692e30fb4a1a496987da4eba4b3c06527cd25961f393aa92bb1f3490a495b834a4c924a8c801267d253e2e69340929b19149ac4819900220620e1c1a5038506f60d281bc838306940e043fd87ca0ff2201c3e5080507c60d381f088530f9c21441ed834e07b2416c803105920ce4018832905f200c417482b900620aa4a5c801250d252640092bc902b200440a442587ce1092215c3e70855205e40088169063200c41849058fb64f5245ac905116922a648288a8913b241444e48ef92ba23ba494c95d12b523de4ae892890db23dc436488591ee221246ec95111b912364a8848c90d32544434491b92a2246a499c97d1265249e4be8926924325f449048c992fa232248fc993123d23964c988e491bf267c46f4893933e224a084c99f021124964cf89248d5f26ac35748f1935623c2473c9ab11cd219e4ba8866928f25d44c548899332222242fc99710bd1abe4b886ae926725cc357460d92d21832498c9670c19248e4b2860c8b07252c2c148f3929a160a478c9470b0523be4a7858291bf25242c145139266144a46ec9310a251236491848c86b323cc1ac48cd91e20d62449c8ef06b10abe46f82ae90cf23741574243919a090a084c8930211001e433800690bf217c003486990d2001a436c86d000d4ed640d864927694fe631086eca79f19a403284d5084d4e5602f93f8a6e701949e742f187de0bc231cc1ad272906fe31c81be807301949b94035806a00e29a1c5d3268521961f68864a62f06b498b532987da4ca2964c077259104560b981148e83202c3a0425183620942103c1af040d08160d78204892b0fc424a41df835a077a0eec1ad03b907660d681d883b706b40ed4203835e080a207c3ed081d10561f684148d7b203435e443b87de10ea15ec1b30579146e1f9851a83af06b40eb419982e20662413c807104d49e61c7927888230fb4208440d87da1032979c07525e54c9e03a9326a5bb01e496e531187da4c4294dc5bd2535438602f806521c150d625c841084e70db41b3832084db09b41af8272a867117498454238b060d64a11894ea86319e4984542f8082117404a542d80da4c22a15c67526110c9e23183ef0a8e0c9aa14c6b10dd5509e9de8426a7cb192c9f25285877a4a12a12c11102bd508e4ae88f2a84301ac11093d8918f23dc463541f906a1f0aa0ec03d268d506e24884caa8330c141bc540b8ce6502aa0bc5db26554bce0d7831d25e5505618887e90689504e0d783110cf608129ecc1af27b124de4cf8936a8234a541e6540f8e721684089851a88030f9420041ef834e07baa06c39906f14f260d393f904fa4f22a05c8350f7d082e03a81af063a082a9eac64927a91de60d78778a813183ca03d3bf26111de61878778a80b01cc97153d98cf64f62a01c6b1106a1c3a983c04b268d4b7e1f09306910725bc4a88883010d154603c92de8a9b15442a65401918e183447b8968a74301dc9d053318b8e4cc29ffc63b0a461d7a446c99711194ff60c9815a91db26ac4768358a7b719bc9ed53fb8c824f729fcc66109c2109a9fbc6210e2510e61f7866f08ca10e24b1c1af0ef11e6e3cd8963118d4fd61c98268a7e71ebc2ae441387da104a9f8c6110e254fbe2cb85910aad4fb61b68298a7d70d7c14c53e587da011c9f2431386260d129d0c66f07de11849d053e98c3a187c01153e787ce0be49d593cf27774eec48d53e5898610429f1c4c1096216829edc64527b515362a685a0a6430fbc336846126414f86338869e8f3f1e7c315498d9036215218dc31706360de24b1c8f71319243e4cc89630c1908260d7820890d721ac48753df8cde116c32286a2a7bb1ac437753db88b61a729ecc31104114f5e3588712a7674ecc37553d58e6e4f4e40d876ea7a322844565365849a0de2484d3651211199e0d3866705f207ba9e7c1a70cd207ba993c671264d4f363358712a7970f9c0d3866903de)) (q (ReplayFast.packedGroup 6 0xbf2a56c48709cd52ae08b82eca95301c401154a7818209ba95cd2b91061529693b84e6a17319cc85c539b8da6252c9cd825aa9470ecc933882e925b24b427154a18e1220c2a4fc11f02fd4ade95b82ca8d7720c449684e6814b09bc05286bb09295276177949b86da09aaa4cc5af0e9e2052a4bc57d095552562e8948aa9271d3c93c5491876e0a7aa47c795105d52360a282fea9170eb4a44c785105d521e073829ea90b4abc8d154838ce208120b3d47702cd520649388a49287250c4d948f791ee2692a3fc65103b151f64d088730fb151ee24a85a0a8f3268c49384aaa8ef228444b547584d251ce12486eaa8e301240eb546f82661dec191546d83e60a62a35c64703b151a603b8436a8cf191ca32c03f03b5516e321945aa8c719a40f6540d8eea1dbc158940c9227244c2145461805a021a874c07121d14ff603793fca8bb18cc015887f10fa4c34460895b0382133c1c2823d28b9517e02a8086a8bb197c02b84cf03de0a9c1d488cd850e2364466545b8cd61fac34f545980e650aa76ac5231da925c6329846712e1430e03890c2a7ef186c9fb5457808a076a2a1c6530a85135e26b81c0a8ab011407f54538ca601348cc5451840e4a14104544f80ea0c3c10442e58092194417281dca89b011c207544b8c9e1052a24c55325c5511e329804d0829511635c8250a88718843088774a883009c02980868ef3086c3bc4543809a104a2a0c5430a821682a1fc27d099d50f616d812891e718c4479543b8bf615a24b8c04712e123ce20083ff0b5a143c255892711e5466e10f919aa87317ec2b8543785b60772a1ac6430fd61a72a13c07726154d9e331802726cd2c2631f8b08a78f19849e3542388d21a829e3c027278d507e24786bca81f0ac419153e79222221404353cf8c8a104a9e4c66300ae4d9e13e808726ce07b29e3c4d326c54f063fe84730d494eae33787fd08c21a8a9d1c67d040d4d0642f888701694cd632881dca64b0ac41de8322a54f16142ad51b18c1e4c228d7c03f012946ae30781daa3530e5c94f51a7818213228d2c06b0129468e33586a0a343191c0ed519f81f2132a8cec66b0d39466e33886472333082410381dd250a076a8c1c65303b945fe1b3826ea2ab194c0ed443980da10e22c4c03f03ad133e32f821303d913262648589099d454e41a9324a1d30a5c33b92f0a1870a5c95e499f877e0c8a26bc2bf0259017602e90e2820306140d0405d8202267c112806b01f219c4103827500ba11c423b843f231643a426a805f2346430c04b84a10066135a874c99f00ba1a0487451518bce237c4aa5117a316445638f9192a21f0ac417350f18cf6081a877c24d0c5543b630c86eaa1d71ae404fc09f04a143a687491ab08ee46a2874c46308ca46b2080d0e322f643a48c5805d087e04048a6899f08e2461c07c93cf122a069c02f84d507ce50e485e8097006604d4431499f80ba10fc874918b00be13548c6846f01f2267a080d3cf122a069c02f84d507ce01a407c9439217a061404b938f02b644440809334a1d3462c02e918908ca01b48c7871f111e464a873c5e1034143969579356a1c319ac86ec6410d3d00e601c892f0a011f76321866d0fba1a7a86cc3c106f142e695887c8a163228492b4ebf80d24e3a447c67525c515b63f1941e88771cdc3ed940a84f716e426240db8d62206c376405da3160174887827b00d610ec06d90dd21d2018c2b68095004a010401d803d21ce42c486c84a11d7e43b4338888f274a439487794210c76148c8788403277a259275fc063161a14dc87893d921c915b611090e481b709ec035843b231615b406d84d5275646a206dd18b00ba443c13d806b087615b41128095004a010401d8671040e09d475f803d01b5223e338822523464674a1093a3222e46c48d785370a463b2206dc05b230e42f4888918d012e12849d280db232a223c291863b25a2100a75fd15322a242e426a805f012e128426bc4d701b515b613d806b0876443c02e918b0ada016c75f8095008200ec8c484d5133f463c8c3899f21793afe9f3827a922f00cc9a0456d80d610ec2b68095008200ec48b456d8442453a13dc56d04f64454872915521d509ee8bd827b2316135402e910f0ada4f249e78915123a231c8a680f92872461475f8669034e017c1f38537028e05240f880c9217a465c43190c5006619148c34ed58c76100213dc56d04f64f248cd87f90d4915b6871910f00ba462c30080f922fe45348c4918522f60f9c02d81a721c24f3ca1c89151232247409e8135027e251c46381f10192463c85e8863161a00948c38903232a3b543e5856d23193b5676a87e32782465a8bfc4d5231145f675f81451c6545563fe86a4a22b08b48724fb19f62036a887d10f27564632887c601278d438632f86692355431633687e70d45430648d813f085542fe3fb86a4a177367c0a48d6a9f6322440034b0d806619749a093bd0851267e01993410cba509a48bd0b922aa454c8a8865d09aa017c019942726811806036843684f701b44cf41778bbe066206ec491014d036643488c480bb462c03490e1001a0094020803b00ba05dc0ad8185286e09ec87184d500be50e406c92f30ce2081c13a80dd111e22449688917084e180433291a7218a2c2625083fe81b3017c26a90bb22fa50d404b80d909af223c44892d1122e) (q (ReplayFast.packedGroup 6 0x19047b98f8b08561ac448d843f08c211cc23b8fcb1f9e4d3c7a6804f00b212843778087039e071c43f8c8b25a2049c1fe442b9f1601fc7e380031ee63f7c215803f1e9a1fdc7ed8fcf089e4f1c5828fca9fb71904239869c885701fc0018641009e11dc63b407f80061904026804100963e947a6807f1fa611b42158c778fee1a7248dc00f002219041b7859b11771ac434e87f10d4110ae7c58f4d06e60da40ba81710cae19ac338866f1fbe3ecc14d8fcb00ae05947cb846b0a5e4e7c1799373118a246c21584e1146911ae0b9817102b501fe106820f1f823ecc3388fd308da1ff4351400388d601fc7e3804d00823e947a68fd30006083410a820f1fae3f047d9864508da1ff433886a280070d841b9826f08d63f6c7b9807f1f8e3f4c0268fa504b2012c7c580411e9a00940df88bb117a222c9d492871fae31dc7e784a308a602d4001808698ef3f5c7d281bf117a4ea47a6846718ee4e947e580590896021a9d2d2c9038531de7eb8f4d18ee112c7e595830e363f7a63bcfa504b23d340b9817118ee0594aab81591f2d4a1e0268fa51fb63dcc0df88b71182012c7c580411e9a05c458292871f9619c47d9937302ca0bcc9cf8f96960b4e840e1c1651f2d01fe7b98fdb08d60d841b9826f0b3e16341fa8637094a13340e182591f4a3f4c0248f8b007e3d34012807f160a0ffc48388c1274a07643288fe50a46047c6f853a580923e2c01f8f4d02e605c410681651f2e3f049cf815b04360bcc2a48fb326e63f2a582c43f08a21114ac28fd680ff00fc7a6804906c20dbc0e581d500fe11442228fd71f9619bc9d593a505d501fe0e580491f1600fc7a683e5004a0ffc483956f160a32bc03f80ab2afd55be0248f8b007e3d340b9817102ca3e5c7e0939f02b60cac2b181a0838716342cf83f5099a3dcc7ed84a508d60d841b9826f03860124ab78fc0a74b10fc9d28fd2aadf55e47c582dd2add55e67c595791fc9070e2c6859f07ea13347b98fdb094a18dc235836106e609bc0e1804f1f8204b416f8d25104e3f94696874f1a561fec7e95585a6163f2a0e1cfa5004a00f47c5811f038622f498781210805560e22f942aab0310fc2299459205555fe08c885eaafb17e4285557b823e3e329f3d3e707fd55e62918d24aaef0c3c9cf55718b9254eaab7c11f19cd508e3388206a62705d40b880ec946b03b47c3446b86c20dcc137859f02e616340ba81711fb63dcc9898fa504b211ac26584cd07da008c0d7861f138e3ecc51a820d2ae206fc7e588b70cd2019446081ed04ea03b451c80d51f0d28d60d78fb30c3e185c502821128463f5a235cfa504b205cc0ba8a35094612947e78fc707da008c0d786171f66104423584691e9a08cc1078a04a6273dcc7ed836106e609bc2cf81730b1a05d40d693132aea008c2668fc7041a0fbc252863700663f2cabb8b0707fe024c4888f4d110a55baabbc443088a3f5c1158f4caaeb05cc0ba81db035a18540115573874a0f4251ac17302ea28d451b8022aae34c2422e845b046555be02c8086aadb04fc0c5556b90660bdc14155698cfa01e4a29556781660602aa8c4ef0b4e02cc0c094812aa155962d494daaac70e8417d83d111d223f2ab0c80d0d6e1682aafc1b1035e0a62aaec5ab293d556e0a68153004555662e388030b56237aaabc1fb04655556125829eaaa70fb41f884c4aaa3169c255554f8eca1db4315554d8b8e522499785e68e8f1dfc3a387d2aa97170c2e38ea4aa93186c3078774aa8f120c23d866f25c552261d69488aa8b4b342f35543a59a17a2aa0d2eb0bd554fe2168478aa7b165c2c8855aaa77063ca9cd2eb0bcd48be1dc83c710b5429e91790a7088a48faa9bc329064607cc1a35535a4c653c2a63c50f0a510a861af835b03ea531a14ec2a106ce0a72a99c50f11e154c60f98324aa5f07cca96c2730535540e36995029027191c0ef42c98ea20e3436988131342268c47288d3059154ae33d8204aa5316a44a455278a2e0452a92c1e30505548e11e80d5050d53fea7f89a0aa431c0ca8fc3b30baa20c2a8ec6890fb1546e8e9881b23ad54661c281b7059952be08b94aeaa2f16cc40b52fd818e4bf2a8ac8db050d544e03a8202aa2319340ec48db9166236aa87c1e305010b260db825b06ae0b22a86c7031059542e15382c8aa1308f44cd89a311aa234c4bd828304b6084439254898b8e5222a83c68923e9097611e825caa0b498ca6049518b66254295bc759256d12ae24384aaaa070e9c38085d1257154062ec883ca9ff24e429454fd83fa4e4aa7dc869126152fe2e694bea9f30e9c41754c18ba25302a7bc9a7292553d61c487591029250e4a1853ca9d702f4a7554f3848a0f1414f54f18ba60ecca6054ef8d124852a76c703106153ae05b8022a9d3071411754e785620baaa72c5910995538e26394e18c96104a3eac77b0d021f52a6fd293102953760998324a9171754a4554db879e536693f8816a9af165c26554d58da2121ca69c81711ef23dc25352b787124adc40a54d191d222baa67c67704095336038829ea997498c41851bd841e46f2a64c1fd298f039414c54c5915224eaa61c879132953063808830a97f1e0c41754bd8d124742a5dc5d301aa0642a5cc2690c9a0772a5bc38f0b6e1afc40b54b5838a52c4a59c81b04d552c60e282e8a95f1d0c17542fd83c6) (ReplayFast.packedGroup 6 0x3f2c26a9598ab3703ec001505182e605d40d78079004515b6188856c9feb3fd482890bf82e242faaccc4a10882022c759559781ca000aacac5d5031d56062249580aaeb0124aba55938b6e0e3c40b55919f9e134c7e54cb1a4da0f42640cfd708963f2a5daccb1190203545da558f89b2135481853a380f24e8aac6c5b7102d562e0908d9cab133ecc1098fd6ab0f05fcac2c8a9134e205aa45c5d5291649949a247e7802e006433587e69177190400b801906de166c33588baab0719d49eb557fa62255e625b826eaaef126c478556f818e03faa1ec7a70aad3dae0b98029278250f47b555578c46185428286eea58f4b1c1ff553b824e07029e6c6b127994e460b9817507da0104011531386e60da498948b98c824e420dec8b903791fce10f869e8fcf19041b7859b0d62438431587f30fce1d02a2fc3d128bb4ce41eb531385364c4a9f4c027005a3de2974d2e90dd94d269a480b4a7a71fe434f53c7a04a111480453c18056009c7b753bb8cd61c3a9d5c84303414e463358c769fff3ffc584c64b16114bd632592f49eab03dc7aa530f8ce6500a97ac4b727b93efe97a86770ce63efa97ad0630cf63ef2964c05908512c167fb94031ff928460b9804902551de6358936889af03f423c41c384223e920bcc3ed07de11fa03fcfc71f9e01563258b04800701fc7eb8f7302e205e400180551f9619740e18f4d008200fc7e38fa50886084407e8fc11f663f3ca1089172aee3fa44838f9726a2018c29b8428838708541098fa51f823ecc0248f8b02e255dc0e14055800605e403f8fd709ae3d3410a80551f4a01247c544d7800605e47e9807f1fae00fc2318fa504224bd47d94055842a084c7d28fc11f661de40e1400380fe3f5c0bc8a110006015421f84d71e9a11442298fc71f9e2c2625b840c89af01047e3844d01fa3f3a02ac07f1fae05e43e380251ee60154020803f007a03f47e38fa51f163f3c48b891110de047c0e0405580fe3f5c0bc87c7142200947e980031e9a015404384d71f811f1e31886331f8e01347d244d790fe4c34968802516123fa43f487c71f8e135c0248f8b1daa3f9439b82dd0ee9135e0128fa509ae013a3e3c025009a012c7d28f8b03820afc16287c71fc92c269d4896f0cb61a343e587cd1fca206c1b98361276a1bcc0b1c1cf04d101560b9817100b2015c02a8fcb1f663e5c2a48163061e3f02508c179004a3f4c03f8fd71ee6000c1b983610c5a183c325864d0c923f1c1348a112722013c7eb8f4d08a23e9458488bd09ad2c269d4930f16123f3c043805900aa3f2c9648f96a7233f947d28fc706c20dbc01e8f8b05de148c162808f191928467d281a51f8e0f947f2802506c20dbc0b8820d042a08447e08f4d1f6600f4a10944f1f160bbc7f48f970a460b1439787cd020633ac5ff93ff015604ec42f897e82f33f4c0b981751422008c30a8178946b083410a8fc1286e3e920bccfd3146a01fc7eb80031e8a3f1c0ba81731422008c1f78fcb01fa3d3494383fd1ee616542cd93911fca05e4106821504263f047d28fb303ba4f64a2782091fd23e5c2b0832f0f9a14dc5be417987de3f2c221865d07de3f2c7e980fd1e9a016401984eb02e217ec9d28f8b0a463b544f58b63120e24440bc85c90bca4d44442895308525104935956ca74b05cc0954a11800628d47a28fc700fe3f5c7b9837306c206b41348a1108a203f47a64a119fae06b47d281af1f66084407e823314222814059850514254e469e987f51f814a1e0b981750c4e4e427a2c64b08ce2c1625b8410946b000c03f817502e628d401186170c4a0d841b981ad04d22c147a2843f08253d167e78fd70e3e06b47d281af1f6608447b980311e8a4a1c7a68057010e03fc063945ca50f3f5c0d68fa5035e3ecc108817108de284411890bf8bfa0f840d04b058b3e16345824a359f9e01fc7eb8f730006167c1b983610b1a0fb41f786150c463f1c2638917089a12844868b07130611f437786eb04d2203c40d8fe5146a089c7e04a3587da3f1c3188615142a077434482bf165a1d743f0872f1fd101fe7b980030b3e05cc2c6817500fe0ff451a802307da0fbc7e38fcb217e3f3c26384a108822c1c7e9847701fe031c7b983ed1f8e1284311864106e60d8437782691fa605c44ef83ed1f8e0fbc7e584410fee17f434f8b2b041a087c27b85c90b5654ec7d983ab277542fe03f83fd0006322c7e94fdb84523f0251ac07f07fa000c7e98c8b1fa60d841b981ad04d2189403f80030c82167c2c68a35160b131c3774a3588da104a215c47108250ff60b9817527d101fe7e983fd041a01fc7e38f7300060dcc1b48a351f9e4d3c250842b08c23f2c657866b0ce22c147ef8fb305363e1c269827d1b2532be32087f70d3d10ae215800307fa28d4106864101fe1a84582c37306d205d40b8866b0ce20a6c0764a35841a4f047e0442b87fa08347e98477217d0ff67e9807f1f8e3dcc1b9836907fa19ac338866f1fbe3ecc14d8fcb08563d3407e84771f9e4d3c2508441011e32ba215c06502ea05c4222936714690ff603f8fc7004a000c7b9837306c20ff401e80491e9a09a47d2842b1fbe2c147e78c8b8fee3f6a582c44f278e2c247e5891127422214a2f8f96923710fc23084731f964f1c7e7442b8c82167c2c686b112361bbc23984c687fb01fc7e380250006)))) (q (q (ReplayFast.packedGroup 6 0x51c7e9846d00aa3fd451a859f06e60d842c68f73098e246c7ef866b27f632bc7ed826880ab051c02a84731fa501567fa8147004a01547e3802d09be3f2c03f8059146a11a425e8003010e21f47e9935111763f7c9ca80f71f0d11a6abe8fd280ab11a402a407f887e1114224807e89bf137c03b8f97004a05cc0b2812b1f15137e1f7802520a2051c3378ff502e605d401184df1fa63ecc1b4836f26424e842308fe906523e5c17c8aa489bf190421f840198ee3f4a012c1471fea002400180471f8e0094222844f1f963f3c7e9866f191500960a38ff5004a22347e0402589be3f2c0048003004a051c51a8ff51f6610047ef93c901e23e1a200c66f0012000c00780110c821ac420044df8012000c00780111fea051c3208a3500b23f0444684df1f663f7c98989751f0d223633882232b55198e078800289bf1ac433584018c561004a0184de88031bac06186ec828f3fd40a38401087e4f94331440188023f5a444c1ad008a008a3e3c64b008e26aa200c147141622240238045008628d47d28fc70f8e3e2c0788f8700a6021c43f92d1261a54ec2004889828e282c45e888907de414451a8c811fea21fc968888c917b22241f790511416051c51a8175018a094c582895b117a4ea4640c08700ae014c0788f84960b3fd40ba80c504ce3e92505c88907de051c03e8ff5004a00b4015802920a2282c7d78f930c9a568413381df05b608da444c889028d282e32589ab89861052444ca351fea05d47e580590ada021c43f93a925a24c344b78889111a031402380430f8e3f1c7c593991daa1f2c9da8fe4911b125c25e84c31f9e4d2c7e34889946a3fd4129826712b63e922b6c175004a00b40158fc71f4a130c13380c4899f130c23e41478006051c0388fb30ada3fd47f88fff1fae26ac32f800300a228d4043887d1182133c4448fcb0e0a4d8a444d055217e3fda2b6c14701ee3fd43588003028e01bc0388ff1146a2234acb856d20563eec7d089672b3a41822b6cff1028e22340018051001228d444488c5275215b40434889946a3fc40a3888d2b2e3fd4358800300de01c4ace88891f723e7c4c390369113000c0a3806f00e2014451a8889004e021c43e935111e73e5c4b28fe8911b5604820844b203d22267bf8f6d1ee23e0422589668adb009c7b58f76828f3fc40a38fca89bf0dbc2cd881b0e81051e0a38ff1000601440048a351fae112c32e888d09be009c043936310fe21f49d4888926a225bc7c3800300ea3fd43268017001200641b7859b012e1354270856d1f461ac433b93690e261c3c0fa81dd03b6094c05a84970dd6553c41a87408adb197402884290a5e07847fa89651f7e23cc2b68a0b20aa500c82d456da08a41242b68fec941707847df80091fea3d1480a9403203523ce0f08fbf1fea19340048019146a0dbc2cd863127321f2c582821b03ba0b7447987410ef2418a479d15327b1137e32e844b146a3fd47a18f69141621fc43e92d126a2109c21484db09be13547be8f7b1e8a4fa44798f78941746847bb488d911a26ae0138f72911b112c32e800300a228d4043887d26a210a429788c100fa01ec0b88fb313564dca0a3cff100063fd41b983691ffe3f2c6408275053207f403a81f51fae0f9c0018051146a4f04043887d111a4d4432e8429201e3e0c7b78f95012e035c0a381491416217a807c00300a228d4043887d26a2197421483e7111a21fc0d28f871ee63e5c04b8863028e035a7ffc00300123ffc225900f089241027ffc43f2056114c2288fff203d32069e08ff1146a4bd4640500f889611148258f45201d32066408fcb1f0e3f5c7ef865909c24d8a97ac07d1fe203fc9e0936d0006014451a8ff50d624bd46408fd71f8e021c318887f25a20ffc38984970c1e4f727f8c00300fa01cc07f800300f23fc41b4807306e60a640048a351fea560ca6693671f65533622b8054a6cf3f7c9e0800300a207b446293a9010e198e7eb84511f8d07b633181ed04fa3e1a8d0c08728823daa7f8c00300e601f47eb80ff1ee6000c0398f8700f23ecc0288a351fea46849b38ff11fbd468621f845123423f1a970d2e1102d468625b93109fe30da4001807306e601e414c95831fe928d67fa81c39fe2070cac4820d234256840018075146946867eb82151f49070e0e18f4c946b3fc41068f971fae08547d2864d2b42000c0048a3502ca3e2a7f8c20d299a468433686410d3e1f947f854cda34219b410695aaa3433f0485f94cd06d21654335883d2b5a56a410686412b42000c00481dd03863f0416e866f23421a941f0885b10aa4a6ca2385ff08f556b63fc8fc0ab430114ad055a9838656a4ad355ab8c824f4aad4c671299b190410693d31f814f661b98369282653349ec55a79f663e941078f4cab4b1eec19455a390d64ffaad0c64d04ce076aaccc08b2b3d070e0e18fc0a17709f427090bb17cd070e0e1959f00d23e5aac7c34710360bba0e1c1c3001200ec00150c582560bba3f3c17302ea188c31280228387566407e820d2b3e01ac0e187e70c8201b403580672b1e022c862559f81f2000aac7c5950266166c2b0836906e60a647e78f871f963ecc7ef8fe92b1e09f429b8d9e83873f5c0e18fb2ab3303f4106864d03b6099cacc800301165382acec6730e255666133859f0b1a131c001806700da3f3c7c38f731f8e) (q (ReplayFast.packedGroup 6 0x1e14a8655bb85624a141de880d1f8d56e67bc82ec9f7f0e5c7df82e6ab6f071413655b58e1a4caaad9c70d0e164dd20e6c76b039a0bb2ad8c77b107956be40d82eaa8c702a4138497392e6518c80f55ad84821bec14355a990360bb2a50c5d1294151be7a6946f0319568e2c38597099956660da82ecab2f0e94a08559183664e0297ed51f25fa5652ac4c817255a22f2ac1d26f114216dc45e881701521afc8d454e58b0a5392ac0c80d04920de2abec39703a21dac1744a5f94be0a0aab6c4a51de1559e3408236aacb1b4c11e825aaaa30a94476553b82e60acc94140eb8b6e0e3ca8a817e81d303ac07455178a9615aaa8ad2ad24f153d646988a4a9db031c0bb54cd80ea081aa58c5bf0b4152be3b782eaa953174c9a254a386da0a6aa4fc3a5293732c4505548fa4da063aa36c6b104d5519e1cb836d05a609a24b9c20b12e601c40bb53f18c1e4fc2a31d0e912e601d40cc5449828a05aa7e5c6e71f9550fe0f191b2a82f1014830540386da0d7c1b990eea7f70db41af82e881d303a401153e9890212dc23f53d99cb604fc60a53c9856a1d029e0d5a31da94ece17482eb0092076a523ca45148e18aa9cdc6d31a514e56266846709954e4e3d39416a7030acc0115375872e4a0c95082b50c554db69a183af2a294d9e3a182eea01f1ee48075363a0c2002402092e309014d2e14d930d053d4cc6247849104a14c861e288090f721ecc8775315808e120a877d2a121de0de2989c3a507423052943c3a3250d4c360388208a5eb4a541ea5289838a08ca943c3a11ae1486e15a8378a343184c30787c4a2ab0de495082490c5540de1cb9036a18301d44b950bf99624d12831c01b02bd1cee39d862aa0c3120c23c806d25c5416e0358202a0ab09141cb8025251209a2828c357050541260518250a083073c136503784d640ae1678378a04b1bd480fc5df078e20f280dc75f1306248a80ac70d0c55403e3d9862aa0130924a0f4fff87424a4a7fbc3a5031d3fc609e81889fdb1c2ca0f4fe9877e0de27f2c1490b9e06327efc59709893f6e36895169faf073411c4fd3848a497a7e5c4050ca93f1e3158fbd03fe0c827dfc36d04e13ef63d187ad0c553eee15282ea933f0ac44cf4fb9838a08e27d9c24504d53ebe1c7939a9f47200c9984fa1870655927cfc38b2aa12c362238b0c9f2f0ec4a7644698c5e11a27cac5cf2ad93e4e2ea94a29f170e1ca4f4f87872e52c2402c057287d1abe40286ae91bb0fac46e451387d6144a157c1ab055d24ce402893290cf06ac433486183522182246c3e90919090e0d482429f0b0e2c7b64f4d8baa3d32640c3ad190122f61c788bc9f070194a314f818b5e53d276ac0371da93dfe33a944892cb018c4b24f7da43a1f3490d4f7b87de41427bcc04d22a93dde11594668c73013431c4f71876649ac9318f709ee753c499783d69ee317547a6818d0ef604cc2ad4f6f8b4e13f42f44f6d8b6a559a7b5c5ab1ed30e1c2f392cd2ab93d361d9882e9e870e3c2db88a124de05fca579278995f16bc090838f02fd322e0f9939299031734a474bb58b8e179a582c5c3132d04c6098818c94bf498c41682f711d928661b3835b04d5282e2e7813f031926ae2e488030bd24cc44a986f524d64dfc063818e9333179c997882e92eb0ef4a36496786da0d740e2826a92b70a6c14f809d2951246e1cb949b05d123ce1c19498917b16dc0c048bb80e24e0245cc04b29c11e9629888de8f3f1e943cf4177878e05da446c4af097e1682181c6490ef10c0618183510601222602584148fe301a498a47e782e605d444447e58a8e1f0a2b6c6b109bf19d438744bd8c924eca235c5f910a511a632d87cd0d191006004930886df01bc0764025804a3f4a02ad0252012110481d4025804a0154036959e80ab0094acf8a3506de015407e836900d60dcc033829902e23f2c7e78f87088e02245da405580aa3f5a1b7d599004b00947a64055804a015423b8f4c80ab3fd432080550ce231da02acff5117201520f6c0f9045d01567fa8641004a28d41b9836905360dbc2cd8f4d1f963f7c7d9805503da000c989803b1f0e1f9c1fe84e104fa1a8434e8a5f14c21fc20f6cfcb00ca3f7c0b8806700d23e1c0f68f9709c209f446290c117cd051e03880fe80ff00649ba40558cc219a47de40259fea051c32080251fbe19ac2348400804b3fd42358055004a137c7e5807f146a1984446446b804e15b47b9446980aa3f3c7fa802509be3f2c03f8147146a3f4c2368fc7005a11a433684bd07f911a60a38fd308da3f1c01680551fea009426f8fcb00fe28d423584690fca3e1c0388fb30cd222eca018ff48fcb00b402a8fcf1fea009426f8fcb00fe28d426a93630cc2500c7ef4469828e3f4c23587e508d211b47e3802d00aa3f3c7fa802509be3f2c03f8059146a0dcc0b9836902ea4a1c3f3808710fa23049a889991f6606bc01180f11f0e4e5426a8fdf14321094389852f28da1f12235c1471fa611b47e3802d00aa3fd401284df1f9601fc51a8fe90cca11ac45dcfdf111b56449b1446b946a137c7e580591fea009403f8fd300aa3f3c0a3846d1f8e00b425e846b1fd21994358936309aa1c4c14b8f8688d73fa4332817302e23ecc4b38f9708d614bc2148159123a0bcc4639372897b3fa43328059010e4d8c43e84d526a23e1c03788f288d3) (ReplayFast.packedGroup 6 0xe9cb8956a587665a92b93c2b906415c960f983bd2be15c8e0f983bd25655a561d396948a3314643a0537b875a59f43ca814526f5558e1539562ae430f0c30f86250e1e5a4ab8fc80b05760de2b8ec61f0c4a1c3ab8dd26b24c64bf2b8cc37d29f559f62e6967cae2f0e247ed5715adb24ab47c05713a8223e2ab88c1ad035e08c2b7dc357054a5beaafdd70b2bf636f2b87c3e123a94afe09392beae1b071c061826cae171c0c3808da0adf30514b7c5709935a5c1e4508f8aae0b0e841d38e64ae0704fc0b555bf87c243223a9c3c12b7d1d263a487530c195c06337862aac6b143c29354f5877e58d27b6c25d29ea3db2b7fc1f312ea0a74b3cc36d2cf1036603280d91f05597e34d8236aa630ef40f983312a6222cc4d98f4d2a3e1dec37a952caa630cc41d985d52b2a063406381332cbe25d2a51c18b026654c4645883529455bf61d588e724d60bec0c481e1018e0a62b2fc36d19155116b2f88a285230a44a2256fb8642078414156ddadba5b6ab7cc3ad0f2a4dec64052e98c924ba2b7bc2692dd31934b7456f5862a0a62b79c2b706f15bc6122929f2ddf09ac02296ed8c8e0772b75c21523a15ba601f81dcadcf49ac931946f06da4bf21a9c245255626b445692fc8513047c0b3428585120d4c14256e58c861a7c30d8770adc7191c13656e18e3a205ab6fc6bf09915b7645489a7252d5b6e2db8f8aa61b19c498656d9870e16c4093817ea56f16dc09392b6a5570e3c2db88a124de4aaa97ec3b325f95b5e44f8f8aadab1afc1354fe587563f92955c8bd2556205ab69c3ad29815b46450817ead9f01348c156cd9146239416356cb91ca22bab64c6d32c1d5b1e3218770a57f4afc16556c5a4f25b0e2db96c1934a21dc7c5560f8b6e0e3cb0788bcad7f09bc135804526695af6022804305cd5aee1d394c0ad730dfc12d50158e164052b5bc15102ed18fe31f81c0ad6b0e64b288826ad674d1cb4356b187320044aa796af85d6012417456ad8baa0ecc0c6559587665652b55cb9d0e022d12b54c04109915a9e30d869ead4b0f4493695d0ad4710b424054ab8e8652aab50c6470c860bb2b4fc145027a3182b4ec6f5018e0a72b4dc6210c321f12b4cc15129f95a5e32486ecad2b496c4185679906a59e2b49c1b1035e0a6ab48c1fd29fa01bc14e568f92f61c92b46c5db10795a2e8e9918504b24322a68d4d105f5499ea8f83b30baa499ab44c21520e95a1e173965903b55a16a458ab8ad0733fc6a7948b1a955776aee95d0ad031934376567f83ee0a72b3ec795106559ee158876b0ec63f1a9b2c80d26c959e61478320acef190434f96758c321bb2b18d631053959ce0a8814b004559c6963966f80ea0a62b36c7011a69486e405921aa58f0a7c14c86770411070696381c0a88b028ca22566bac7223f2a76c13329d959a60f19118a91b1e2ca4656678a2e1682b32c2f71125598e1bf83d2acc322bcb2fc89902d559763a18117298d575e1df95d696532ca4595802282130aac0845457acb2515c173565ba662132aa37c5d5076649ac931946eacb30b9c32882eaacaf0efc190565580ee057a7f4c2b11fd14db611e936caca70ba41bc81b50476096a098c5cf026120662d986d110315946174864d2765593eb1c88aeac9b08c411c806b25e1592e9988378a1f343e412c90e2ac9326cc4598a0aac8f078419056458c9a4aea52fc3b111aa297aa7dc3a707a5079e0f481e729f5590ea608d34ab33045cacc56418bba0662b1fc7a9064558f693f9278abab0ac4aea563b8b6204842965639913205a2396c6870e5958de09094f6ac6b17740aa8198ac670ea41d88e64a6db1c149b656318cf61f02b17c8771365583e454960eac5b0ebc1d88c6cac5704cc0b556278bbe4a32b02c66b2c0951dea3b816ea78316c4b1351bd8e5e4f02838d071231e46f483f5071a0e2084c10a917a8d77174435d56298b620e04b13c12102fd0b561b682d504d5583610191b2a06f201c1cb903704d6163416e8826aa1b0ea4a8642cf872e0b3cb065071a0da084483856258242531ab11c415288e011c13456218c3a188c387561f802200840955281871e4a02b0ec6710471586e28a87a10ec64f22b0cc7eb10a504c62878130ac2f407cb0ac7e310b91e661d985d50f32547aa82c3ad2a09584e221909cabe30eccaf85583871e560ab08c2b1063d57261c795c8ab130e3c2db9588aa2b545445e560f934e2062b06c26106f1582e9318c80ac1301a40ac5607a6ae1a7cb02c66d1079580e1b68268a9ef0e3c94088a929ed56c637a95b0ac03146c2d055ff916626cc7a641498b9e0ecc64081490f3157f61d894beabf71c1478d4167871e059c94042d385a60de2afcc9a510ee32baafbc2b10f520c82afad5c52be701a40af55f1848a0a6495980c70dea5774aca55ef83a2246aaf6c06b21e157ae14f82990cee57a60358208abcf19ac38855e5a3f247d438d91f6abc710fc34655e1807a0bb2aefc11705dd5776932951eab670f14ad955db8b9a3e5aaecc3c32505575e3d795d582aa0c8aae9c13d05fd57462ea9344ab9f16cc2518816ab9b54ac96e820300ea1572addc2b12afa4a1440595baab970e841e855c9a50249e49b3c11726cd571e124826a92e7177c1e38972ab8b0acc08582e6ab870db417755c187062052adfc7bb107956f6a608c4eaa1b))) (q (ReplayFast.packedGroup 6 0x20341ba836b101219d4a2c82990e313d164b88f4504dd157e9a893710a5e157a9d7c80b10121efc3e0852f05e64ebac2ac5ff207d4ebe9d79370ae03203440583ef2e01614e2a387c8a09f413c2258f5cb0a33d7481484452019613e2a49468b09b201c4048854b097612c223844d2005612e8118443200d61261138fc4b08f1c7c7e686751fc56116406880b035a0fb4329862ab08740bc80984451ebd4066318862f203161062a18503288d60fe27e92e18da24b82c1ec63108864e62c1dc66b0cee08cab7ac36d2de960e609094452781602e1d385a9301560de3818fa2b06b0e942e4933ca6db03549b65833871a1b4c97055b3901256cac18c5c90b525dd2c17c393255543661de90d8b05b24044948996b05704849409829a59a2c12c13c13d2cc24d12c12c397250656043895823891e132a215c04108554dc633493709f0709d47c15821ada226b2c0fd26f2b256076a089256b0372284940532f8b9217a49978f4cb03306dc8c2581781f21322c0ac06b040d604e060826caa87550c0be5811827a0eac8e356df92aa228493788bd2b2602a4b6f53d1a5024f440c6580f9f164f44505580d854e5be2c05c38330134cec5da54d987061b4ca6c9662b00f1da4be858058e52600e4bd8958b0031b74a0f57ff86fa0f42a52c0d5294923d6401823d11ea3e5abfec5c30bcd53fe7c0875929fd5f061c3817ead270ecc0c8520da41a114422591daabef0cbcafb555d87025f027f6c24d1fd952861d894a08a330e1caae42bb857614627bfc0771efd0d861b980250d7e0d8413749ab876626aa4add69312b552d61cb94b4a5c316a497057fba376084c8fa57f9875a359abf2c3812fc95c7e0b9971e993b4d1464e57f798e258dc62f55ef8c8657babfac7af0aad5fce1d889caa997171ca6585e6afe30e9c1d183a11aed5fbebd9978f2fdb425422690a8aef35de48dd4655871606020eac1d50ca95fae2e385c917855fa61ad8322af830e2cbe057e79f0a33d2bf2d41103015f8e83d820f23715f862e385c90b86319abefd1dd20f611148f257dd914232babedd2ad12a15f661d28a0aafaf01d49c757d5914222f4054839704de0db47a152619e8622f41b6926093230e944c852eba5d617a2bdac67d0c554bce97985568d7b093c35e5207a40e11448e4520da3c211148f45207a40e1114906507f83a2195283cd7b3212a5ed48545077a0fe41dc2219078afa70e2c0bf57d18732209abbed77d1365532ea658952af9f171ca7c57cd86ca0d6c17457cb8bd65f2699c83d4821f043c09557b9835a5ee2be3c47d07da101431557c5a0e240ac7ec8f4f04263ed2be1c3a71f455f061c78d12af7f11449164fe982e23fa2bdecf4312a95eee1c08180af675ecc91a844524815ee60d8826aaf6f5ecc84a97b58886427abd9c44b08a24892bd8c38329f55ebe35f8024af5b190c32382e8af571e143ca8ea0af5304840b557a7876a0edc96e42d5872e0b52bd2c3992a9e209a4ccc5c713315e8e2de84c4af431fbc177579f875e471abc9c1ad2f2521ee2e4887b03155e76b5e80c4af3702fc01157998c9a51928aac39722a95e5e28a87b10ab55e564508180af2706bc117579191423e12bc7d23d2492112c852578d878220f2a4ec39729395c9e325840caa730d941ad82eea91f0f043d99726a5d74bac0c651c78b9254e40c65181874a523a86cd00f107940ae16b902aa0e7202415890d8a0df471c8378211042a41ca837d06f042646028e3d1ad2152083c8e3578b86da0d7c177578988261322bc3d1b320ea084c8e8578587425db2bc1c5a90b4e311abc0c5a90b4e3a12bbfd26b26894e06950938106f15df649485e8aef749fc1ea577984fa47e2bbbc61b0c1e1dba8e1c1e32385537e1c194de91e723cc1c19292a197432c12c918caeeb17a4975818e85fb0ea417e577385d61cdca57d659295d5dc68af907d02ca448abb7c9290bd514e62e18538a0c7004c83152fda4c649ac12283bd25f95db67c292952cc53db605986d51ed95dae1d78a0aad1f5a3c4d85769847a0a0abb3c1b722211dce7bc95110ee61322bb1d47122395b2e0969112ac9f0a9c08f96cb2e62083cb2756cb854e0e1c08f95d12d960b1ab98c3b3027a5d8a9c5d3570cd64e2aac6c38f114249bc45e958d01525cc2bb2c13f2cc2282a95fc755257d4a967cb92a51fb55d8ea6895d0aec34a9440b569f8b6e5b044a5430586f20c1414c53d9ad3e4f62bafc64125755d463288770ae675d44b998e18aea31d44ba8575d866a07cc1398974aeb719340ef575980ea4bc20e6c33b03991cee946873b0b415d5e0d9801f002e056c19457558e7a0af2ba9c1e320a20bf2b7ec13d2df959f61d6967cadcf0ef4b7357518e9e3822b27c3ad0baa04f4b27818cae9f1ebc0ad574d86fa0b2aba5cf811e114d6e33c935aaba757443c288af11d2574aba4c3ab07663992ae9c2a72ba559261d99649297d591e46888930582096a458c8ad1162224c46c82a52c8e0a02ba3d39b1e021b546a6539b8da24e6aba2d2f51f155d0e1cd8378ae8309dc476573fadb236aab9ec2690d625cee32686eaa57f0e1c95f96d8ae731b7c372900eae6f4f447c557358f5220f2b99c7551e515cc635f826cae5f0e1c08f96cdad9a3e2ab96d2ab11f55cae1ae826e8e7f1cfc28b82bc86a70edc1c98352ae53) (q (ReplayFast.packedGroup 6 0x2e3cb1b8b629f9313ac1f683ef08f211ec30e86151f923fbe049869e9f933f2427583ed07de11e47f79003201b16e47a3500380420044095838f200622a44d38fdb164e04848915003995e2c9c2788b369fdf13ac40786230c2a008400c801107da00747f786eb16523d8436887f924113fbe311861d0c2a189c1f68b63195e3fae45489a72b26252c35f91a7148d3f9e2f885f725193f2627583ed1f923d5c4aa88a124de3e0c45e959301523f8e35f84c91f9b32bc5934fc98b820fcc1f78f890aae13ac1f6847908f6187430a80931f331f7c34f4f898b8a170c59f4f83871e228493795cf11793d9e27b84fd16453d9659684ef16913d8e1eb8b369eaf16dc2f34f4b9eae2c647a58f57163216dc7b1895507ae2c3a7b1c4eb071e0fb4450926f117a564c05495cf0d7e13245834f618942127cac44f5fa55a564a7aec8a124de4a0429192789eaf2c4c1c7819f033a2b3c4ed83a5282232ba7a9c743022e03aa7a8c8090bb24a327a5c38f0bd625544508f49a7822c4a7a3c3f107da554c26386bf1e8b02a4ac44c8d8a46100a4c3c03b262926068fe853722bd25fe07e91ec9213114c318802d07fe24240294309861250624b8c6b10d6a0a7a4b5c60f0c321bba4b4c7df0d3923160908c8c80a7014c229808691834c041de94228feb483483b468d871a1b4c2d488168b1703047bc455f8abe333c3458ed88abf1a243438cb286d719e44b442f1809a009c7bd9568804f0dac01382f1207d12e63d5855688d325541eb42f188d20bc47bc944709720dd41b1957886d70bc41b584670a850dae01c80271fdd019e1c792932b25009e1788653004e4d747ea4027804e019c4628fcc80cf009c7e682f1308a19d43464027882e13ac1789845004e19c403384810a85019e7e280398bfa157a013cf4f00b2162c178984508d25b3c03388091fba3ed4ad087f51eea125c01380391fb21a341b5808710fa23047c1871480733ed440388090cd63f8c2698fc500721fe4441c5e110a520167bc80c126210ddeb1794a086d701f41ba837706d65f147e2458b85e21afc2348f7906ea0d8c137846905e23de4060944685e32014406880911064eec7ec82f10b161fd43908fdc91073f8c178858b11061c743fa871f20bd220e323880d100e1bac38e8fdc900b0bc47e847f5901a201cb9d4707900e2024429455f8ff64dc2235c049286d0bc67ea82f10ff63f12178c807101211aa033c43f05e2019c2af87f526226144402870711061124222900691073d5c2208f50900b019c21f87f526220bc42af98511ea6400c227870720451fd62af806705e210fc2a198510b161c1e2fd87068e331ff42b84707900e2024383458b88d216742c584c72b421312383c7f710a5157e2af806705e2610c7af902f0892413c38c90428abf0bc40338707087e11a41ba83630abe61447bc9311018255fa383d3611eae112c811455f85e2019c9b0855f0896110c7a887191ead157e178806726c23d4c81184510e32400a033c2f11f9a157c17880fd100a612c034806b00ce0064406880b035a1c1c32387f50c55201607e855f05e26114033806b00d23f343fac7f51f32164c1b583750532202438a819906e216647ec8f891f6a3f8c33683290ac242ea3fac4471fa11c6623487f51ef11c1e80984412085157e21f855e8c1b40348148441207d10ce3af800592fe26044b0888b000a02d2178c2f1087e150c7e442f187de20341ba859d10160ddc2c9836b0b1620241b881ad07ca2314318845105e220149ad862b0cae19d4306805100ee01cc03684331e920ca41518f471e963d9c7b182f904fa069c6b78d6b1aee07c4383878d280118364628451087e3d3c2afc469235d0bc64628451087e1944326860f0c620f941b5837105e246c4028807700f201b47a48f4b1eba3d847b28f470cbe1c647b186a904fa18347b3855f063e220a306c1a70e5e0be430688c703e123167ec81ad0c8e5c02441c80b101219e4c294805901a202c1f797b48d1b1c7c7f1446988d2086c7e2446988d23ed22afc80b10121fa42af4469b09211a47a7455f8cf2151c3df4469a70a11a4460896b0abe08347e2868d08963f244c3983d1fce1f2c3e68971275e3faa346d3850abe112c23488c112d63f1410688053089157e7ea93851f8a157cc22868d2732220a346d8471fa1157e23488c527524e14106855f0d1a114c22890068d1b3f2402b94608abf3f142af8469118225ac9c2865f0d1a117c7e6468da03208347e484510d1a1f2ca1c4469a70a3f14234845308a23f547a2939986760cdcc264f459f923f44441c6390feb01341ba83631e89157e405880705ba1fd4ba84469841a3f149c2855f0cbe015c0f782f3101620247e48631130e3f9c441868d08d21f2c7f58fd50f821f944b88fcc910700b444149879016201c9cc455fa70a3f14106880d0b3a202c1bb85930b16201c0d683ed0ca6157c4c3935b1fd611a47f3939985ba1fbcba849878abe61147e6880592e220147f34971900e2024317846927323fac7ea87cb0ce63f8c429871f0bf23f42402c6531016201c16e87768abf611432f805703de0bcc4b5896f26a24ea44028fe30cea19cc7e68feb2796261c7cc8fd50abe3e2426a94411fa225c47ba4805900a3e244b793a900ae021c01380f11ee94e167e282291fb14dc61f093848e33) (ReplayFast.packedGroup 6 0x244443781bf23164794bef8443045647ba351c3ed0d4600dc8ee490da7822d8a351c3ef07da476c08384470892008400883ed0d46425c07a90fd09aa2cdc095812122811a8e08384990d461fdc21f85709217185421f861d18ed1a8e223844907da425491a822d24091266083843f0032004404a8037020e242c21f861d0c2a0fbc1f68499214a424c84e84430d45126621f861d0c2a0fbc4868441089a427c24c90a0921b10fc30e861507de0fb484a9091088e126484b490b806e041c21f861d0c2a0fbc1f6890d121625542f5844f0892114c9128499244d242e08383ed114249bc48588bd2b2602a435f84c9010a2852486c107010a2882485c107087e187430a83ef07da3e0c2b39223089648b4351d0a709331fdc3514037893200dc5b1488b872e0714ae192908e333d7c9404403afb63e1201bc107087e142c01b840312aa49bcac986bf093203ec450868d01fa041c1f883ed099a161459b8a3f11161464542926f2b261afc083843f07de0fb4bea87190fe9222e21f861d0c2a0fbc1f683f3244a5edc91a84190d3a1f7c2ab8b5a880713ac2f54037893213ac2db80370806255481485e8880749bc346403781fa03dc24c84eb020e10fc2db861d0c2a0fbc1f687f50d3a1f2c3ef85eb12aa22849378567250222f47c59279006e18ec201890b121a222c4c180b527fe025c39790fa91ef06a40d58892893313ac24c86db8e6217aa24cc9eb2e2a13ac40786230c3a185401080190022189c00e8a8f01f6000c24c8b290b7e2d1424388cb0d7e1b6c523826d2352009c534928d11ee227c65748f7a4d6498c9a194a113e2177c5ce48cb8b6e23dcac9449981fa03dc07d84eb020e203c311861d0c2a0fbc31383ed168a12644658a470dda1b4c4a59099245243fc4d1844b09c225ec39148cb968a187431184eb020e0fbc1f688cb038a56dc53487132b1a1afc382922b12f21c8c225909a8933185430e843f07de0fb424c49ebae2a13ac083843f071e188c30e861507de189c1f68f5d12aa17ac54780fb01fa4f0445489a72b26252c35f8a472b6e126635087f4820f3d2c4f5810709762cb45b18f5d12f212645be8b6300420044095812122852df640786230c2a0fbc01080190022007428280fd01ee2ca45a286eb02f21b449218681220e1384391449989762cb45b18f4b071e008400c8011003a12642828b292bf23f6a24cc4bb165a2d8c09084bb165a2d8c0838f4b0b6e20041f783ed29ee4a045c7889f115215944d38b792b26143c7f586bf11e21fdc24c847d302e2caa596c5fd13d617dcc2a8b2d0bfe40ea5a4d5f92b252cb62f8928c937b0e4446ec2b106563d0a28fc3ef07e650f225dc9eb0bd6147c25d8f4b07da2554450926f117a564c05486bf0afb1414264451f820e147c4aa8567914249bc45e84a52b25147e4f585ea897727ac2f5810712aa3d745934421818e3e52083c107084227ac7b2856716c5041e08385051e9510862be84bb13d63d2c2db851f084217a4398d7dd12a915f64f585b70b82147c2f48955114232bc1f883ed0b8227ac2db85850a3e17a44aa926f2b261afc45088bd015213342b3c57d164d147e08389eb1eca3d8c7a54107897627ac7a5838f0b6e0fb408385672459041e4f583ed09763d2c2db81071e8e161421096df0bd110861f783f30b8617142e38b3f165a2d4a083c3ef13d60fb49119005200e12ec7b285b7101e20041f185bf251a17042f4895312aa22849379281117a49e4ac9802f0c6a3f3405686c7093a23c408387311692147c46e8513166e26f4498842110d92d2629892330fc248b2596c565287912ee4f58f65071e16dc7b084bb117a22844548955134e17a42e28b4929322cda25dc0a9097627ac7b28f61101e185431383ed1f922cb4806876f16fa2cda806c9eb1eca3d8425d80a91f922cb41f6838f0b6e17142f4895524de564ca4c902e965b16dc1f68b2d169213242e286bf0bd24b2cac94fc993d63d942be8f60897727ac7b28f611e9612ec80680a90a0a15f44f5880f0b7e3f22806c9eb1eca3d8445e9003914225542f5457d871e16dcc1f8fdb0da215f447b44bb93d616dc40786230c2a1afcac986eb10a6269425d8809125217a42e085c90b8a4a340b889e29f930fc41f684cd165a3f247f1d76f13493f261c79499164d3d962ff83ed200e40147f34f6193d63d2c7b08f63968a0e3c2db80210032004400e850529aa2ca27b0cb8f101e185431383ed16c61dbc5bec74f246127ae7a5838f0b6e3f247b08f630ace27ac5be901320192df62db838f1f923d8c2b38b7d16c5159e2b2856716f23f8c5b149eb9f063d8c7e48f6516fa2d8c5ad89eb033e2b8a4f5c8ad2fb206744f54feb8b962d125becfc91ec63d941c785b72c6e2df47f1c50f278204847c4c8a31272149a7b2c56320053d8e7e485b71ec6125c2778f8312aa3e242b28f652c6e2cda7b1cfc90b6e3f8c4aa8f631f12159480c4fe389d60fb445088bd015249bc7f195929ec33d842758feb201a2d8c2db8f6312aa49bcac983ed114222f4054902f8d7e132459350298b8a2cda806c4eb201a2c9a7f5cf611e963f24275838f0b6e188c30e86150c4e0fb47ae8955202640642b28f8916563fac9e0502381f211f280cd0130b6e58dc5c785e70b8a2d227c4cf890bcd404e7e484eb0ace4034b1b8b2ca007))))) (q (q (q (ReplayFast.packedGroup 6 0x15949f947fd937e1ff48914161937e18740108019002228cc0b08a6913e2238419e8333025228841039669157123864f8816114d228cc5478387137e2e3c5428ae9168a0cc455c82a70596238447292631342543494b8b9d10862e525a2cb8f0c2a18744df8a210d3e1a248924ae98eaa2d8a4f8c16114d228cc4df86230c3a00840088b450e261c14094913882c327c40b08b9c950b0084008812893e328cc4df861d0c2a008400889f114420f845428b8f0d3e1a240949134946728cc5108161173a2ba44f8ca85171e066c4f895312d092e2611e8fae95d329a40b08b9d033627c42ea8f97136622cc574416190860582519ca85004200440958a330656066c00c8ab9137e00844f88159027a442a519c20d137e008400c8a331572066c4f88159027a4432519c9bf1f1a0fb48978f9107221854008862705620ed4519940d295e0b9cb43825f04c229ec85a9137094a2caa5bed27f2ae52d6ea6187d8967f0f149594b2d8f1645ba594c39114652c863b48afd87320baa57bc2b1078258fa574d34316892a16426816094f70fc41f686e901824b12523c9671f0d28de94a817e94670ac419582ea942b0e0cae54a0f85620cac1da831e93d70cec0e282ec93871a243eb49bf82422d8a4ddc121164d260601b812116d925a627b8b4e924b0ec4a6547cf806e2db22fac2210411148e1d389988a3f0f04afb44a78242550a0c1c05515e200dc57e85bd15a613f4571809b159e16141f783ed07e6147c57b8adb090e148c2e28ae9266e155c4a9895512ae1dec4508873094e060ca8e87cf141e1a04049847e8307168c28e88f1069e060c4109052894f00dc57e8ae30a3e2bdc02a8af10b7a2b4c27e858515b6171499b895324c60fcc1f7852315d2155c3bd92a31606255449284870b46187430a83ed094e12a435f86d50152207441a8a2f247648e43aa871b14f648d4adb869e8a4700dc57e85bd15a6015457884fd15b6121c57185a307da170c2879337104220744a98955114223c41a7905320b2402c0c1c4a50a46060a28fc05515e200dc57e85bd15a613f457185a30a3e2ba42e1850f0bc6255441f8b032ab2121c56d451f80aa2bc401b8afd0b7a2b4c27e85a30b0a0fbc1f9851f0aae17d4581877b1546171c1d6977d105d041e11581dc80ab0154425810692230e1cb944107820e187430a83ef07da1a7434f8509122112661c0925c80ab0154404801909320154083861d0c2a0fbc1f688450d3a1a7c488c09308f5135e7fa928c80ab015404d84d70c4618743878b2d165e2d3c5d584f10e02411c8228fe68d57185430e8fee80ab026c26b80550c2a188c37683ed0b720fc406084c689af188c30a84d70a0e1baa26bc01909ae1266acd849889af009c1ba836309d6067c284826b159e2c3c58f8b212a0628ca083c3ef07da041c26b847e820f026c083819f159d041e04d81071216126440386aa92170064acd46f78bae155a083c09b020e2c8442086ab965a2c7a083cb0f0c46187441487012d761c3c4da8879020e3f9c40397b1163d041e1f78171208a041c81846a38da21b4c51b45359302479a290c5d70ab1106e01b8afc837f0edc9af4161806e2e5204dc3ed037e148420d809b02c208b49028441241d06fe1f783ed244a106c04d8521247a11340df452181fa026a246c3c12dfd106e04d843f0032004404a416182c248b4221924882c3111c22092348137058404d43e3a3be11148f3409b81360fbc1f6920b088a48120b0c3ed07de026cbd9843f0c2a18743fc869c813710fc30e83ef07da026cbdb94352151026e1f7909f0136058420c8b3682c342b44f58523087e185430e83ed07de5edc854869d0136427c20c890b09d61a8c3ef90af0a6e14d45a293372c72255a04dc9eb0d460fb41f7843f0c3a1854bdb909f215a42a431d869d01362de45ad851d091a2cfc2e2841b10521a8c5bc85a5137e1f2c48584eb07da0fbcbdb90a91eb60f8c3ef9337108e20fc857895312aa2ba45c1872f02c223c493783830d56205a246cb890c46187459f870f1221026e30a861d087e0fb41f797b721521a743e5890b09d642b484f8f5b13d61a8c31183f3142a125c4b490af0aae15742e085db0bba04cc38790ab2d56026c59b870116e9026e39786650c76147429083e30136270c0b086f916a5026e1f187010dee4cdc4dd89e31262254c93588f12d26026c246496987da0fbcbdb90a9087e185430e8968942b10fc28549eb87da425228fc5db0a3d1a8e1f683ef30a21a8c485849987e20fcc24c49118e0242aa485c3ef07da242c84a909f08824292485c3ef07da242c224844f2449242e1f783ed245a111491e46a387de0fb49e38f588c1b17241d592ea8beb0fbc1f997f48bdf4cb40b5410796422c3c4ed84d509a6499a02ac5b92aa500de08380370bfa0fbc1f685ef1fce17fc02a45ef87de0fb42ff860c893317d42f785a0806f041c35180370932113422083ef121647a224cc6a3020e00dc2268441089e12641f7909f037f4904116920a806f1a8c24c8037037e47b401b810707de0fb448880f912f2429c05488bd1152269c1c787f7171e52645b1497988a2584a488c037020e008400c801107da00745b183f716521324437c6bf1691159e2ee81a0837f083408383ef07da17ac4aa88a124de159c94088bd24f2564c017863b191a) (q (ReplayFast.packedGroup 6 0x188e51491848c3b0ec447a44f3aaa20de200ec01d006e292c421801d149e28ec0cf8161003a16ac7b9819b1391007600e84f307e118562d5957089e7067c0b080a903362ae42d584bb871655140c043f187e20fb426384bb09910fbe1c593c0857b171c3d2401d833e058400e84f30c46185437791f1057a1afc00c9382857b007430e8615057a213434e401d803a2c7c8f78b1f003247cc38d86230c2a1bbc58f83e12421007631186150dde2c7c00e83ef0d560af43fc92108d57007442683ef87da0fbc355847a803b11dc58f819f02c200740cd83e1018e17ac4a9895524d62284597884316561a8a597c6230c2a1bbc15e921096575654591c9df1f0a272258fc19f1ece058200ec011003a031407f4b0f81e20a7a438c871102d168e1ba85a2960f111c229909094c31c0c3808a60959f5f8c8c54a7d804e09a2514d1b30422474202ac5fd00a926ee07394f492d3547cbf9883089e713cc59184f9161d13ce27784f3160d242e0908b748f4b17145a946a396623e1452746278f4a138a2f9c5ab1f1628a226bc5c71ed513161d68fa28887400c28c40f3aec2547a00cc3f107da588400c84eb14fa058407984430b7a5e8c48684c70dd2026e0548ab90135110e53e816100320fce01b896881e729f40b08f670031026e2d585e712aa22840c0838b09ee28ea00cc4c507e603ccb10809b107200642f98161130221742de85eb12aa228422184d71f0a26ec92b44d7947e048492b4443945e3e145694019901224349468ff500320af44208161088628bc36a8ad28887110c7a386d51391110e7a389de803300641f883ed0885131607986230c2a1bb435f9621098a05840128b2a898b588407984bb121a0fcc87344bb8c4618547ad86ee87e7588440480f31072212442183f30c46185437685bf057a135a1f9c19b2c4221240b088430b5603cc31186150dda20e441a884701360fbc1f683f30ad615c42f58a690ac214144aa8133099222848e380a906920602221d59b09890af63518a4b0daa2cba079d6211012188c30e861500420064008862714fa05844c080f302e224341e3819b0e260914073829902ee21741cd882104d60de48cc81c52dea0af2079ca7d01e6068220dc0c7015203fa079c41b07260914b1083c501e629f40b0898110121bd4311861d0c2a0fbc1f68443097611f434f890b018203c414c821f10861bac7d9490b8d020e4c13786bf0bd6600c39144bb81ea0e4c122890a88870e4c12283c502c22604404861d0c2a1a7425d844301ea242e07c8acf053112ee42184ba8837188c30e871281e7588453e81611302188c30e80f3121a066c389824501f62174410882504dd03ceb10880914fa242c311861d163e1c4c1e281610a0a106c1cd80f30d7e1bd44ed40f3848a0de430e861500420064008862704de09ac0798299233207cc0e282bc8837188c30a8a690dd63d247a3841a9e9309141c980fb04dd2c7e53e962102c226042b8809a897712ec58f4b2b8b763d42567c61d0c2a0064008800301fe09a410e919894fb17f404d49dbb00a17aa2d1c02704d505e608b80a902f9026e311861d0e1e3f2402a81610136168c486841b14d217242d581788b4701540b0809b1f92168c0c18a7d0b8a05e602a8b2b02c1026e7e48f4909d601540b0809b02f216f4282890d159e3d1c4ed417980aa3d2407d80fd01ee0064acd86230c3a1c4c1e288090a1605e47f386151e924f7402a850b01f63f345918a3b0daa02cc8664fe7803200441cd824504d2466c14c4fcd9e9203f40bc868100aa05842d584eb0dea0f5c4ac897b0e553f267e68f49013600dc7e48505163d3db61c58f6c9f9b01547a496211f9216fc40480191072566c9464fc9908658825d5c03717553ebe2e385c914053d2602a81610c3a18541f783ed2c4226047d7962101363d24567803710862c7a7a4c09b00aa05845878fc912aa228404d83811e913f2627b85ea9f5f11ec7f784789f3f0d249e04f658daa3e7a7adc5bd0dd926067ad819b130220fc20d49819eb624342d1883f14fa26041eb4f6387063f6a7b0c37d2b953d7e2d58a8e9ebb228428c4f5b908e439a7a5c38730713d1e2d583813069323653e934314db00dc5364b83806e2e0a5cec7e1203d110e1f783ed173a429c2218c778896424a5cec3ef07da488c4bc923e972b0f2c0d04b8fa7820484a3b4b79827e471a3fec43f0ff92d8ebc88954968b13bc2f4490d82e22432595c5e713032554450898124ad2c662f28af1a59a4f0253ec037169d28a653e8f8514512ba6a8b8176957317142e489e2951f1794542d2cd0a3129a601b89fc94670a9cb974a21823e05aa4f8c5c9027a4d14457926b1132254c0b585e5024226ec2778b36937f13c42439478921b2024b134529adb2531429448e1810a05ba3fec57101351cb60b7889911fa0f42266d7d9027e5982255c77b281d085627884aa82c308545c7816115e200dc5ca8381137e0fc41f683d511f623fc450897b02fe05ec2d185b501522cac26684c70d7e1ba427595570e5a2c6210ad61f042a26fc88e421582c22bc41c08215065e2ae41d083cd11f622844864215951e085419a8ab902c22bc41d083812e2616c45b142158c2a00440ee8a21137e18741f780192222447c3fe91250d16084410a8b1922324194a108209289e44b4885853716f2) (ReplayFast.packedGroup 6 0x410c078819b076e09147f992852506410c822896724be0744a9d804512b62c9c0cf8299258e01ac03c80fb121a3b6c76e835318692436903890ca08b410c06090292086099c1768649076e1bac0788970a0873fcc94283b7250609141c8929104d2073c8218b5301c24b1a821c391048a0edc90d904301ca3f52821d37f00e21ff2818d3e126ae1ff2814c2451fe60e441db902928ce0d841bc502f80e601e414c50299fe6010c1db953b02554066355968923093fce1c8819f20320dc401382e91016201c3b787ed1fe540661b8802705d2201c404876b10a532c6658818ca02b0874af45013914258a2807c24d300140363fb8236a00f49b49a150058a2e05342ad4fff8f6e1ec43154ffba672179a7fac3a71fdf52fc7f5d25907e12ed62d58bb49fcf0e0ca6d4fa3a98e3e8c5054fd5848a3f527eec24525ce3f5614c929f121609a251bc381146e0fc27e8c11730353f361d38fc986fa16dcb894fc7acc206327ded26b26853ecea5293429f5f0e04a0893c08a5316c40938528826304fc0984fa3927222ba7c8c30f20b53dd6130826506f11cf6336873d0c55015e016844f00ae4f9a571c619065e0ac430d860f15c53d9e7bc979909913d6e369894b1346269446988772d7256649404f55823e4bd40bd443780e610da7a8c6b10cea18aa7a7c4c90c72462a7a4c3832ae53d1e2d285e694c70dc44038363004e298a646c5c925d51f1639b87db0f892eae02387c7082a193c4134b838d66028424a4011802243625bac01122a92db600897a496a70044ac84b4f80224e0259bc0112e712cc60089672965f0044b3d4b2b80224052074c01101d12c9e00895b2964700449ba4b1f802243ba58cc01128052c4e00895ba960700448074ae980224c824adc01112b51e7e008879e8fcf00443f3477980221de2181c01106052b8e0088fc695b700447de4ad38022556a563c0112a9d2b0600894ea957300449bb4aab80224da2315c0110c55008e008802295472a8c88484d524892a8e26984d922012a7e036943294f70cbc98d4107807e041a438c5a90b8e21c2251cfdd1fa2128c7ba4a738b5e53fa01cc0391f8929b6020840e94d343c4191820294c70b9c3bb4a6187063ffcae04a5987063ffc93c4a4f8fd65b1a525c0271f5a3fec1628f90947f19043764a3b804e3ea47ba82591fb928be33882252bd1280e0138fa8807300e47ea49fd81f209a24f1c0271f6a3ea41078f4e93bf277c38287011b6d277e78a87031b3d275e090817c93970044137826b013a4c0a4e4c3bb2d1926ae1b6835f05cd26060268f792352460a4b4c01101725e6a486d0852116111c84348c5823e2312485c0110c9a1de243dc0110fce000a412c00d259d2076008948f2029129640e84a521a6127c86744a589461294916481da496435c25092368a3b039c0d043f3a94249949a143ed8fda4a6a15ec78329f1060e47c957282c316ac04dcbb500ab4ce41f84037a1622552010c0e707864b9a00ed33b0bcd00661c08af08023015415e801d02c2260442e8161057a007401b8021002204ac0d0890d103a16f404d80192f96058200cc161003a26042f589551142243400c901f0b4a0fb456d818315a604849e085c515d2121c1a780f722a2451428e913c813713ac04d4037857a00745718381006e2db44208161034216ac4868825104216f459b8b2707ae3d944aa895f147e228443c8181216e02a494f8a62857b015400e8161057a2b8c58185a50b8e179c4a9895524c622847cb8a5907e628bc09097d287e7007400c824507e6275c351c3c3290d0fce2e385e712a60074c0892fd15450af60b085ab057a171c1d385e712a6255493188a129820fca15ec5ab1216495c45082bd26a50fceb148b3687e30e04a7d409b9ece29ec2de83f1121a026a00ec3f31496067c0b0819b0d463ebc2f4895324c6007443d8037175627f47cb89ab14d921ee1f98a4b033e05840cd86a31f5e17a44a992d724c6007400c880714f621ec50189df1f2e272c9bf80c71476278a43dc3f31496067c0b0819b0d463ebc2f4895324c649ac43d89691f2e4d0c5a9487b87e6292c0cf816103361a8c7d785e912aa22844a9926b003a0e4c00c83b726fe09143fe89ab018e21ec0c793450a3204cc1a48ac7153e05fc4e4831b02ca03d47aa4969a4c629cc53089688d47292c0cf816103361a8c2e4884314d11a8e0cd884314d2210c1f9819f02c217a44a9926b07760064c088aab018e293c2ed883d0f761a8a555c01d00324dfc6464a4f9f2a2e0a525c19f0b5605821f9c01d033e05847b38a7b07e528ee38094ac94530ed44e449f186564c6a4e8c5c71f2d23d61d898368ffb0edc95947cf827a18323d2d77d29111a8e01b8ac08be7045c0bf401d833e058400e85f313021ff435185ab0f4a00dc4218a4a8f4b067c0b0801d09d600dc3d28843169d1e961c585c516311a8e51f8b130a0a2c9c7b28b368be7067c00e85f30a0a1a8c58987cf109a1ff2351c19f02c216ac00e84eb057a17944aa88a112a6498c9e08349071628eca608a4e8be7066c0cf81610b56007427585eb12a62554935926311421a8c2e387a511ea2c8c1d98f4d031a1dec09985f313930caca0748f591ea0eb41d989d091eb16aca6089e313e22aaa3d2c19f02c20074275839f076e29847d146ef8766282a355c3e123a1))) (q (ReplayFast.packedGroup 6 0x47c451889910e605bc0b5807d026608cc194868113731dec3eb43598b562bcc0b88aa10682553457f8b0b07322be41ac892915690d6640085ab075208f41c589b9035e068c0d689a506b2564c15682ab0db21b2455a8955114205fc32a802f015609647adc1e722f52ad62f385c515ad29160ca84bb06760cd41388a45145a29e45508aed070a0a9c55a89d30a3221dc5cc8a57047a0ea41ac880310022bfc41f8af8973306bc0d883c320a52ad65508aed0b924d1493589530b923d1c56f4a45948a065419d827109760682533c37d06fe289a522c195067609c419a8a671456289c52283a10b563fe2533cfc3032a20fc19d8271066a0dfc7ad972115162ad45cc970514ce5ffc1538803047a4d527adc37f2e425fc41e888f911f6228428c8a7515363d6c5284fc3832a0cec0b8827109760e7458588589eb7200c11e870314bd2d0609e816a962f1f4ca6183d4961720241e392a0954b44448598259224d09de0908276832b0654bc997110c3e185c049869c94e32b0c0b08ab494a7299c0b08a70832f0f44a6187d6832b5c4434d87f70fd61f7cbc981af0362005c00f80fd01ea294c58b8159154a06740ca819705320dec8e68b4109ee13fc5854b41897606bc5768a67250e2914928823d11f63f0c8d9966523b12c5eb8887df0d361facbc980fd035e06cc0d683212f9a09c48e68b41162e13dc5854b4189fe13d45a04aa5802e007c0ac8aa5033a2ad427f897e94a712ec0d781b1036606b41929065154228ac552907705d25f341cc8299157a294c11e8f5aa0ef09c455a84ff239941968ec915905f246ca7ecc00f003e04aa7dad0f321f60be486f4fa99eba26b24cec23d133912ee1ed84ba93e727cc3a889cc897700e425d4a1b85d23d4c1734a05835e06b47ec8fa904223ed225dc1b1036641941ca83790b1a009435f884f104e2134843908b20ee005c00180a902e206bc0d695a70466271450d8a1f140a17242d884baa117187c30b869f286a0cdc0499792a10f41940d881b3072a0de42c680250d7e213441390858c2e18a43ba5065a0ca0f7c83bc1b1002e06ccacf8378a0cb06c40d983df06f20f8400b8003015206b40d795a702e25e4c0cf89c5144622f450f85c90b6e551282fd02f173e2a543aa8b68a05f40bc540874f1521414e0738298a09f047cbb35047a30a41d410791b2a05f1d443ac8b649f6f16dc7d6d6c12b253eae08f91369f3b06c40d983932f725ebc1bc4f9b8dd20e6cbdc43b987720e549504f8f835e005c00f81b302b6595c0af4a6387420e8c529482f874a0e9c4ff478fa4ba2d2a3adc5b10d5b0e847fc42c5835e06cc1df81550f5e0ca213ccfab1f0109c6138812104e209de08f8a8084e3067c0ce827110962a0456f819d04ee27e47e6884513fd09de5b483a51f9109c642588450b6209c453c8a37153509c61c396d92e2a228457c89f911f655ca121d49f16ad065e16281b1035a4114121827714f20e840cb92a1100e3eb454a85b700ce5f9435f80a904b209c4513419784f2090c822827714f2007c0078129078e2a6c40183c314a20e841c081af032a065c54081212c52446c88690db113e0bd4ba04279a08a090c00f800f0252005c0ac89cd027a44340908a8084ef411412182c5036206cc13b83db06f109de0cd8017003e05644e6813d1f39090e153801f001e411409482c50f9606bc0d881b3035a298c1bc839f1f36047c1c38f8f2226446c7db82771ff23f341f885730b6223e447d926311da2284471882f106205ecba6878f04f21ab412a80990c7a1d6c4c1824284ef3edc0d7811f22363e3c1c382a707b609dc44f8ffdadb22b7a13bc3db073e49ac47695d113a60f0c0cb827714ad3ede1cf8fb71ff20f6c57f4ff9870e5c4a7dbc5ab0b6e2e644258ba69f370eec7cd4fab934e21e4bff4a638c2e18a45318a4a84ef09dc87a4f9b878e3e3642281a0858b003c00b801f02e24114094902f02b2411c16289cd027a3e6a162c01f002e05c48178159035e06b47db8fab1f363e3417c82c51ffa1f6c7fc5047803e40bc0079045025255ec53a502f86d205c40d78017003e06cc8175045801e007c0d981ad02560b9a7fdcffb07a9410e2e485d50ba63c6a818d18107a940be18f974f064140a627894ac9fe707cc98d490d82e605d401186632abd099e7e08266900b04f41d585ab238d099e82180c11fe60edc122826724be0744821953b008a256c59386f5100a4a140cd890d09ee13f471d8c3d2bba3bb2486c2451fe6410c1db8391254254ec81480f901e203ec560829900ea232e8b3913102ca421a133d043076e09141c8921b2052099c176864901e2214614f8779053120168219029100a214413395a890a30edc1c88805109e21348218ff3250a4a0c122921b254254ec92f896705aa209c0e8804520624a6c20a85870b0a256c9bc819b01f203c407d8ac1053240bc03a847d0ac2157c2b893d922e9201682183b71fe64a0c152928507224a84a9d8245208a497c4b381d1008a256c37a8b27100a40c48d188510fbe1fdc0cd80c101f203c407d8ac1053240bc03a847b0aba0fd44868f411e063c6c368848709e2232a486d3d90f323184b7c8c14900b0914822925f03a2410c7f983b72a760e449508805018203e407d8ac1205e588c23e4805848a411492f90431fe60edc9418967100a) (q (ReplayFast.packedGroup 6 0x2a1c47d8955142a3d1c53a85c9058a27323e4d7150b5609dc92b8ff911420e941d0895513ce2ab458282c516ad1e3e0d18b9115161aa6b8a8b5e8347068c4a486a913e61e3c3e481af036606b43ea89b7105e0d6c19087bb103d20be0d6882f143628aa417c3810742572c4e083588f9327cc35489fe8f1f27cc35489ff13e625243e446a98d520e04422878f174d1aa64a481a304e206b442287d50d520e8441782c5158525264f989cf108a09c41978948939f27cc4ff89f30c2e003c00f8629036606b4095876f139e0bba4f9c1a313e627e61d283a7074227e45d38257157927ce7d78b68929316dc0d881ad12922b0c50d83a1149a3f9cbf283970d7e518a4a4c3a712920fc47d7839711f649bc4a58a3c939f0e5c50d8a492c6e28f24e3cb9f15225c545b246a9835a1f5435447c9872e26da0d1c9cf034606743e485b70702271c4d3881513e60e94a4f9713150d271e1c08879115255cc940811f13991f260d881ad138e22f4054928f0f91271e45489a72b261afc0d881ad24be1f263e483a5138e286ebbd894a8f9316dc1c083d111f649bc3e4949f29b2271a4ffd02f04ee03aa0d1c8450345273e5bf8381293e273a4f6c32d1fe5273e0ce89f893831d0c47d8fd105d91aa62db94d90d5226de0d981ad14351f264a58a408d530e5c52641a3834609c430f81af002e007c31481b30d521f24197904506b60c7c0ce815a8fab0e9c1c085b70fa925261d389b68d53068c13886a9070225240ce882f1382526c4ff49c187a223e49318c81293e273a4dbc381036606b42db835926ce28da4a4c1a304e21aa41c08ab3170a5a940ce89ec8fab0d64a558a368d5306bc1978a3883470e040d187d512920e9c4db89c1173e2dec2e68faf1f9a0fc4033835911f218d4931883129f21aa43c9878d203528e67c78324936f25241d389b71fde2dfa4dbc949074e18a430f87bf070206bc0d981ad0b6e3fd41ac8a370e861d4408b8a8705de0d6c0ce975692932e9c40fcba30702252447d9573103d2526937949316e11f563ea8b851586494447c926b1fca207e0ce89fe8fab0e9c1f888f924c61f54a5f8ab3292a2cea3eacb7b19022aea3e0c5a907062df44a4472d8fd61fbcb88427984f20d4495b41958b924d12082c5a92b81036606c8195097604145228af3210a0cb455d8b650db30e847d74359ac7a0f42082c0d90e86065425d86170c521f2c0828771065a0b641ac86d915f249e4550899b24d64d142e98ad68db30e041d283d111f223ec935926f0e8649e455e93450ba62d2a1acc35913a62be4550819d048616dc576954d15fd0d661c086d9033a090c1ac46d993f229644e7435994e2572c47d926f24f22e440b08ba685ef1e2c3e9424382e22c2a082c7cb01b2065430b8629020a0cb43ba410586b20bdc0828f5707023ebc12189e686b312ec082819501b21f2c0d085d705ee201c30f81af002e007c314881f108217f44178359065a05643e0855b0b364a841e4838107a223e447d926b24c6228436c86c916651b66b148b708d935654b4e951e86b303643e5908485ef041406c8195097628b41c589d30f96185c3148775065a3f0a082c7cb01b21d0c0ca84bb035e06cc0d6819d173204145168aed14ae0d6419683bf14f2146408f88a3113221cc0b5816f026601f419487d5046504160b880d9020a207c58541058976065406c819d020a05c440381b1036629c41df9322820b05c43e582f306820b64585925111f6240445089292c522d7c5da8b7081b31cb406c8ab5033a0f5447d88a12c522d7a06cc0d9020a0e640d981ad1fb20bba082ca45032a12ec1a08ab514ce1b2439681af036606b41df8b9905ee1b642d5810502aa53d419480f50ef608cc34085e114a60e8c0cb46d994ce0bdc12b85ab020b5ff408242f792aa257c450887907a20e8c28c8a5084af0efc0d781b302aa5692082d745150d03662f0872d02e2291425d80d9073a2c2c42b40d98e5a2e6455a8a45032a08341968a6317320e041e88901125216ac06c85e70b8a28e206cc3d1120224a42d597e511f6228492b88f901b2019c2f385c516950366055802f0b565ff40d781a3035a1afc12b82591f4e45ec476810514d60bd417b86d9229a465c4db8a6501b210f42a591e694d70f5c55446d9835e06b48bd862905ea0bdc8a6919703264de487c827d23251b263968ab5148a06540d781a3036606b452489c106fe06745cc8b8b14d616ac11e83a3079a23e447d88a124de495c0c08519022e047408c80ab15220cb41778abb07322e7c4008fa12b8223b436c86c904b21ccc7ad4f57874a0e844e7472d8e5a2ad47ab8ffd91f60f527abc8a1166758a44f34b258b923d5a513c5a530211cb655a81950e5a0cb4007801f036606b409582ef06f6289a572c13d3071289eab988f911f649ac4509629155a4d142e98b328e5b12ec0d08ab504ee0e943968a27159628f2396cab514ce0e94396807d2ae623ec45088f924d60e94bb6817b015205fc2b985b1164a141cab7818e959716c47fc4ab5948a065425d800f003e2bcc5168ab513a6439c576838b20ee0cb453c8129023e2b7c7fe92bf0b622e3c3aa88a306a2452c7d189390bf62b94b1d91450ac6113c56550778716274c7e1caa1027a60e456f4ab595e606bc0d981ad033a2e645768a5706b20cb41df8a790a32) (ReplayFast.packedGroup 6 0x1cb60078a448e23003c7a846a9801e3ffa333c00f15c518ae00789ca8c4b003c4b4461f801e20721b5c00f06d5004600780108c2f003c5b644bb801e5f1a19ec00f0e750c160078b36858b003c5984277801e299a138c00f165503a600780e884af003c52941ed801e2c0a0d9c00f0f3d06c60078ada835f003c9c841ad801e2b4a0d1c00f158d03660078ac0812f003c3154023801e008a030caa903b5007e0308666802f013459d400f867a036410689c101b2281419e820d058a025c0f68347097606c40d18017001e06b40d79071012a142412b86250c3e03d407c800320e60c14388801f04e21aa200fc33d058a07b406c820d068e06c425d8017000641cc42a800f003e06cc0d6881b218909c638e87212401068e19e80d9041a0b140f683470c4a185c1cb839903461bb45168af90da61aa20f6c4bb067a0cbc1384097802e036400781ad035e41c450284bb067a0b1400f80f9000606841df92a1012e0cbc094827703d9025e19e82c501b2083404b885c89770364106800f035a0cf416283450fde0cfc00f81b309760d6c86246a981b206bc0d691ff232208448df44bb81b20cf410682c5068a1aa439684ba8d530364106833d058a0d143fc86a9140a1f8c19f8171203e4a841cc819d10b11aa65d18b990d525c72396ced503411aa619e80d9041a0b147c6834489770cf41628aa101b208341a287f9035e005c00f81ad02b2274c09e914d22ae08448b0433d835e03640d68623067a0f663fb91ce867b06bc06c81ad0c46083430f86170d3d0b1606c820d0c3e12ec1c982c52f7256ac50242c587b226da12bc0d9035e06b4121d1ef231608448dc41ed81b206bc0d691112232084489240d9858a090c06c81b1036607b412b83932f721afc0128a2b07b627e44294257858a06840f6885d02e20b1412180d9036206cc91789f883db090c0d880d9067a4a440f681ad04d20e6c354800f003e04a4396827704ae44ac57c875915bd0cf612181af035a03e411787f9046507b612181af035a3dd419e81ec858b090c06c82c507365ee42fe881b035a003c00f81b302560bbc13b91228c53175c97142c5833e185c314894904e21dc40d18af914f20b14007801f0252047c89549498366090c06c8397035a3f6417787430362497c4a48337252202a435f81a32c1e2be24a4c2430362036494881af035a07b2364c7a7203d0ee61d89274858b2bcc3a88a7884870ee450686c90486288c0d18a1f1732281c1d182c50b8a285a121c3b9141a1b245cc8381033a281c50f83a30b563fe450483990486602451243b9835a12ec1c981b104d61afc36483b914463d147ba46c993fe201c3648a0d097626dc4a48f9b073e0eec503819f1426289450f85a709fa60da364c9c51f3a28941c083a5035e0f4c47c926b24c61b2450383f3142d3e764e289ff0702210450f85ab306a13dc50b49ff93fe28340d181a093ff288c0d881ad13fe12ea7c7c3d32b1a23ea7bac1b1035a4fd425d4f5ba00e4c627aac6d31ea93d5e9a2926d24a13d5627b85a924e53b5642581a2812f0e641a34031812e00c25d3c6d100cd2e8e312861f0e252e7e389961697230e5c8394b8b878627e25c2c96325e52e0e2de882696ff073c5a94b7d846e00fc1184b7b86320c541bc4b71835a008c1258ab92356081a5b4c05b012e3ec25b2c2b72a4d2a4603c8a9096bf194c2354b57808211bc8d24b4b8e86545259dc2dd26692cce006800902bd25964b293bd1da917e62fc847326b12cbe1c68b19aef6205a589c17315820d82585c5c72d292bfec14851895ef13dc2214aed84da5b3c2644ad78b6a0e947fc4ac38da2562255ec3bd10162024973880d048a0a64555d2af15552aee1de8245053207f4403839b15762b040b996f295770e6c40383bd048a0d8498e8fdc956b44cc0b2908885730ef41b682b910a12ace374929b05ca09b2556c3c12cf1299e1978a669553009c7ba49d78b62275a15ec5c705792a6e0b895d892f311344bc4a9586ca5bd2548c02723351cf60d9873c9517177480249f1876a27c2543c32f15ed0dd61b38374950312cc5c141078c8e041a2d1c3630b4529d6370900883cf0e14b2341a7834e079a182c3bd060929c61d4975294d70d44b7d4a5f9006297a533c3bd165d29961be956294c70eacae94a59801e5ac2167c027059d295e1c6956494a70cbc5894a51b08a514a526c6412bdd2926013902a86eb0dd458c4a458bb64cac8078ffe94830ae43a04a3d9f7a254a51cc39b0dd2529a515c1b1036620241dd837893ff0e4c13480a92f721afcac449f9900e5d0a4f9c6bf00cd273e4e781be93cf0f141bc49cf81e209a24e6c381293d00c601893492699271e2da97e49383187c30b93d2936f3e7425d47178e2e54824a4c3b71f3920be1c0981c903f0ef419447d587023d521dcc171100e0ee23e4c3810b6a05fa3e0c7030f311e3eb47951e8d53095c53c42c5871e60b41e9425783460e04162905f0d522a2c54a8a810b5604144d289a7301624a443c8a9b2ffa3d1cae58a870b9229d412b89cc8d530b140d1878f0d522e423c7d05f070216ac4e3878f257e0d44b89478f8b560e045b492970f820d644d289e7074e0e844948b71155a5ff412b8b56858b0e043c785ab058a2da454a96d9114225545828b7f13f25c4a162c7c9150209dc92b982b1142)))) (q (q (ReplayFast.packedGroup 6 0x23bc00085ab07ca0fac3a189e10bce255449b852515c200042d58a1713c323bc00085c515b22a7400085c51669247e00085ab142d060e0c187ab8f5623bc5638b008307060c00085ab123e1e9c80f86f513c22b8c59a49e1953a060c48f87a7203e1bd447780010b562b8c56c49d585e625cc832491f93aa060c1e388ef000216ac1f583e7123e254c4aa893d114224dc7c58a2315062b845ac92510b8614e4557853b0ef60cbc099940e93ab23ec45088ef107e27541c789e127822b824f0c0010b560fa41f588f9107e275440088f11243171449049d591de2bec54e8b6a923f23bc0008b0516b22a745734183830600042d5891f1626179a48fc18311de5f244ea445580020f941f3868709fe247c22a48ef800216ac1f583e913f623bc40091510b8a060c0cd89e093f7210c0c187ab03362802477c183033627ea0c1c0010b56172447789ff15be179c400835512a625548e3926b114204cc0c18afb027e3e2c9a28b81152e2afc546c7bb145127fe47780010b921eac2d58ba9100227fc4aa899683070f2c0c28183034123be00085ab11de0d3c56f48ef800216ac2e485e712aa22840c287ab0306068442193c116e51eae00085c70b560fac1f4880322a110f6971843d00e605da3d0c7ab0f42025a000c18300022e6c5b08b03030623bc577838100022e6c40183eb07d216c45694a618656099a477c18316c204842d883e507d623bc49a852691df060c0008b9b158a2cc2000c18300022e4c477884315dd23be0c18a9d16c113a681284e88c170f043d9883c8c130e94bf246078a2a4f22302c5d301aa40c2301c2a7257d16ce37288268003060c57e8183171a2d0c4778b470b962ddc0008ab702aa2a1c546971516c100060c18b3715de16dc407860b0c12000430286030c0e0e842d98ff929b23ebc53084332fc92d1e0c185b710020fac1f488f1113e32bc5b049ef81ce05da477c18313de2d0c0c18b3715de0e3c2db88ee966f060c59b884717192cf638283af2a452cde0c18afd95fa2d82598c19b13dd2bf61c783e50e9e4f04a62963a8b67060c5778b9315fa16ca562c3eb07d2200c5624b2f8bba06b40cc4b2b8492091ca3d4ae389ee2b8a58ec6d3165d2b8e1eb892b15c52c6e99c8a14962717144f04b118e862ca2581c5d116852bf62788b4295f3171456c4af3878e1eecaea4ae387ce0fa42e284e295bf0fac1f485c922a1247e2f5891f12ad299e07180df0045285e1f583e90bce285c4a9834f11e129163a1929a942f0fac1f4801d06aa45424fac32f140927660f183009093048c4ec41838306067c4248b0115c2060c1f283eb024216c4293893b115232bc4208afa9093060c424819f159a06744ea8ad90baa0f9c1f484f5142d27663aa852a925b581434e4183830621245334183833a29140c18921953a2cd20c1c381074a060c1e888ff12420f941f3868709ea11520c1c183125a2e940ce884113ea2e842db8b47070623be40088ee925b060c4248b1b125a2d1a0c1c845158e0674424818313b224b44f04183830621244258b1d125a2d320c1c5d50b6e060a496c4f51259240e0238902925b17441f383e912592b6e2da8ff883070e0c1f483eb1006060a569c8f1113e4f02563ca9d16e52b162ea88f08b670f941f485b294cf2a745884a2da5ea3e124f4ca67132123be1d283eb07d2174c477890107a522d61c184f11589212651688b51092067450083a713d128b6424819d108227ec516884513e927a67d789e8958b1c144c54a45953a27a22d9c3830b662912560d77b252d2aee54e8b6695431d542944a9d87ca0fac53cc5b102423e24b144a7386965232533d01311f5294e15895d6948b1b44a694a2dac6e27a24a2c4f10d7522d60cf8849033a2752424ca2d116a21244208944945b212442083a5116a3ebc5b948b59092213c45a8ad929e2175440189ad13fe16c457048b5944a0ecc45a4a259fd653c2496c92d2d75285ea78892d8e0224b243ac87509c522d67d78b34909322d4424819f15f5212645a884917520ecc50b4849916a212457d83a5142f3ebc5b548b5944a285c51288b4945723e47a448b5900222d41f583e90b6e0e3c47888df113e23e44cd88ad25024f047c58815268a1d0c515957315c128ae08b8a2b2d5a2a745948ac4945705941f083e507ce482c902845d2111289640083eb07d221142db838f144a060c2e98b352c6e2d1a512c84510922bd4b1b8ae0943f1afc961418391e2060a50bc5d30baa2d424a2c19f160124fe3689592916b0f941f5893f126e22d42d88a1e916b158c49f8937144a173c50b8945116a5f6409f8ae110925ab45b94a2596b2288e2d88a22927f158c49f8a250ae6285c2d88b58944b158c51285d30b9e2cf2512c93f07d60fa450b8b59144624d449d88f11152200c5c388492c522b9a511c3e507d6287e0908526942f0fac1f3813f0a7514b61c8936e8a5714ac2ba852c942706c4a074a0d81d20662504cf2b1e825c5470d4a07861e0c44a9e4a0585622bf24ffc3e907d6237a4e9c37d023e272ea08817a938b1b7404b49c19f0229cc4d2857b12523d1a4d4c72b1352547a4dbc5bb104d25a66928ce72e2a34b24a4d7331c2e3c9c3ac8f3c92371a440e2925f149a246c1248763012d20761de83312a5d1e7e073829c8ee3067461d400f801e2aea39dc00f1625) (q (ReplayFast.packedGroup 6 0x152cbbc4f9b86fe42da7a8c5c71f363d423d2c5c70f4948266be87031d25481eb0d876b012d1af624986bca3e75a8434f51f18fc61fec9f751ef8e0213125b3d26f16cd476e1c982b10a5a560455c815700fe503a8dcc38f307d46c69d19413061e15725d4c04108292d9ea5b8b6683bb0e4c2ed8ba90ea61eec33b94cd040e466c3898a29001207728d7c133151924963818924a3571c4c4e451a58f5e43e28cdd13d0e2546663829004a16309140ff90b10611460e203847c860f1ed43de8306a303446434f51678b8a52b28aacab904d1451635895e6a283192417750f7a1c643dc10890f2a27b0924a3651338bb620d42b0512f90421b7ca3d406f80de4bba82eca4904d10c1e183905ca25b1eec4f844a78b56129a893d0fb1b45447e32096e2a23310b4336855ca22716149dc510daf0e4e8c240510b86da045455c5109856a2e1a804d3d72011441e2ed8752a1ff120423d864526ad43f662498111c8943ee6d3954d1ad543e63dd8852a1df091c0535009a0121c4a876c7b5012d42ee28a90baa1b7082c2ac50d9838a2e8203dc42f00f5433613790890dd5431621781f900f52d960a78b64a1771ed45205013846e404c117462b957218aa85ad18d237608448fa41dd8c220772859d6ef04dd16661bc85992eaa156a858c80b1fa2168a857c5870b0a12e2856c041289542ae122839329724b0a853d61b1419427630790eca1370edc1228393258642244b886ea917f05cc45f5093a8ea09b2848c1c527f64a42845cbc311ea2eba844c26f0c9a09a2843cb4d1fa14216b8f8fd08e7f17141c445998b321cfc1bc50778ac21f842ac505f8a2a1cfc82ed581012d41669d187f70ce253349f95057a5ba1fdc3ef86712eb21572826c2a7023e0b2a822ce9d195e3ac2398c7311e8d28f651e83d6a06b1da481a8b20a07b11e40208480a0730ac43d783bd065e503c1759035ad5e4d1a7efc5871fbd40ce9cf9346a05f19e43368480a03b20d480e502d874e0e8460d502b8af63d1a813cf0f1e165224723502582423bda7e5c1d10ed61a547e550218b7a185a80eca750d5114a63aa857b0a51406e138872ca02f1eec1924fff8f763ffa809c6470d392e2e1228b8a95db0ebc80040c381865c34576501182e6599a3b3c5151fa116ce1cd87670b65402e3d38ffea013092413749e7901209144f350058b8a40a2800c5c92ee93ffe2ae901f28b205da7fac83d13f219dc12287129fe7055c0a780229fdf430c7ec4feba7f609a2529c32f14a53f762c392a69fb30ac41944fd18dce1b8404b407f8f7a1ed403f4fc3ab4615627d8c769253522e626388b909953e9e216869308f13e863f687fb05d53e763ed87e305d50b4e01382d29ea320c47a887091b0a52246b34c77a14e25e463b92229f370ec4bfc4a0d8d1e1a5404b49c187862832091c12313813dd628a87409eab006c28b947a9ea33a3ca448e249dab0adc4fc4e11923e2ff2538c78514e137360f182fa9753533ca9589c88bc716a42e287050bc6600c94c4ba584d209b43209472974714647084ba1935652cc1764b9b838a4a44136881b27f504be00a8009025d207e0ff881e97334bd4b1449e193c20a62495c92b20512e4e0899654971b1c149cb4b878dca1b7c04b4b818e0a40a25bbcea52f5638a25b9c61327f1297e381823d14be266a254c3f709512db620384c896030e8c5804b6b847e069a5b1c5c916c524c6434893096d317147454b67914249825b1c5c518992d86203804e846b08d43f582ec96b30e045c74b51874e0e8472f4b4d90164c725a3c3a7074a319a5a1c94712452b8e1d28ae2916f217c45b400180022da23a4c0010e91069e00081a6800f0004003486d800221b242fc00110bd24c60008930921f000448749238002248a4b0c00112c121a6000886890c700044314b37848e0b1259ac3a507462faa598c5d316270eac09e812127a12c0e925972724592c061d08d6e95fb0ea493d4afb9f724a24196897295f354ec942815e95eb247c6ff4aef871a3d52573c3371f710e261c4983e95c70e846094ae185623d0a233c32b08cd2b7e7c58dcc95b3174c7884ad383e6123406394a2959b04cc3bd8a291abd2b1e19596e712a52b163a7947d29252afe51497d713e12aee4a5927f2cc52ade97491d6955f174c38280d5268649dc814445587321afc40d8454953b3d4c1744a97874e496c7cb4a8391f64c62511c1c52b19285e122972312ea1bd4063902894030c544f0c11113c127fe1a3832493f70e8c99e49e180ea057a490c33904cd247e27b87012f8523be27b98328f57016c0648525914249bc2924539875e13dc06a98308a4b00041c785b7250206047ed8103005e4d02233c39105623d0c1f5445585de06d4b5c443d96c63dba1f5c8ad135a3d34b5683e98ef604cc51443e58d0e13d492941838cf210f2000c18311de000455d8af4800300041f28921123e0f921f3c0a92fc90f96477800115f200042d583eb07d2454429280010b560fac1f491510bce254c49e88ef08aa2b343d583e507ce14e4813900108da119c81690210f9a1c7c81c8835206514e64778455159a1eac0c183e50a72402c22b93db207a413438f87cd20ae20d482e453991de00041f283eb07ce116423090110f9a14e480e854715cd149629288ef07ca0f9c82c9035202e116422a8acc8a4b) (ReplayFast.packedGroup 6 0xe440cd88470f3a55f439d80d92126073c8ed52f58bd6255493785a711ea31ccb8b8c08a5e72f9c975c4e50f5e169cbcf8133145217ac4a9926b2686172413f884711ea3c7c1c48e06a5d30f845b352e5b02235d2967d2cf1cd3604473452cf8b4e22845b3981119194b269378dc31b822544a948ce316ce3592962c93f18e54ade03a81588f3b1e744e152a787760cac896940f254319dca665295927e2f022f2c5eb12a649ac9a183af302217946e596dd1c9d46c619b83910776466c0ab912d056207ec38986b920e6449e0ba979d0005436e04780fea0b3110c6034f1d888624fc6b14be789ca17842b8850b17cd074e06c8b8704de09b41248ab903a6025a65fc443181132367c28d02978b110c6e94a5da1b6155a4e1cf8517b91e762d385c711ea10f45e242fd97e6338c2e4843c828305ac0b78133028204dc2b088630ef621fc17e808684ff13f4272884d236213943ce905907c203ec1ed9293224e17ac4a985a71e3a09fc57689c31b4e51bc22182b11ab5270e2f5895710e60e5440387011eca110c6718d6506c214b41588b9b190e1a243eb87d90ef61d0ca0789f116524fecb57810b02ae2dc213fc5eb12ae21cc2d38a5d0e0a1c0c13f8c55191a3db422181331a76381c5cd8a29197e1dec4e151278b4e449c949c71523a93c7678e8aed2513368c7b98dc09e3b23d43828f1ca42717145a24be787c2483a3ced1b109ca41642f589551142254c93587150b4e0f843ce80c7242629745769595251e4002576cbe70e022fca52ec8f50e0a2bb462a479d8bd6255445087150b4e484c52e80ff01524a243ce89d71b614a2647a870513ae3c3a52ec5eb12ae22642d3807d25264a243cec7011b3a2f9c52e879ca5134a246d8529391ea1c147879289824205ba893d289224d4a3e1a493c11b614a2647a9288a24f449c380928d9aee60445f952898e0a3154c088e50a363210c27250598336139282bd05920ad431604690c492370cec48d40618c9a01825a2c5a7168940661f09018a09b46c4ae64fff82aa3ffa170c38720990b4e17082d291df1714477452d876a14b293fc37f24b940b61d2902c9f2309144ba4a919ef62a425abc22116ad32c61108f9093db0ef44f64667877a199a1acc38106b124361d28cb086d30da4486527b82c2312293ac3a3074a2f926e3d7ff1bd628546e35273822e5a1a92fc3810b8e2a5a7dec3812d29139692f8fbd09ca364c1d18faf1dc5139627b84e4a4db16ac52a52659f5e3c32930cff91c0d497e27e84e4a423047c9e84fbd8dae1392726d2111d1d1b5e27b84fd1cf517962e48c8d0bca04f44a98fbd1c991b1e7c28d14815b22f4ac980b1015a1b1c36b893087f73e1468443f987f60fe4498525b82060002929d83f0b8a2f9a5a1c3972b1a494c5b3479d8b92169c2f489551142254c93589d7278202c41a49001031a04d400046cd8e5e1b343618b430f3949667c58bf6a3370cb40e2931b03f6466a272c4e521cd494e0e28344a48b0acc05e812aa4875ea474e523f9f0a3e2c672523b872e2d9a00cc0191e8d48e62e380550bd148deb1492339f1635728b3d6292d7636c2272d7cb09c936b6b148dac94ab0e0400e44e589ca29547a8ce910db63a2252ac4e514aa3d42822c5c5168a255445090449ea317146bd91b91b0d295652a84e51ea23a142e297810bca25544508caf1cf93d46bc091670b8a3d442f251678b8a17944a992d70d921bd48b380c702ee04cc2f2895711322554937893f2f523a6a918ce8f1d224846b1b8e88a4133a147419077ac6e39f2822d55d1f0a4f046854f5192a6255493188a12942411252ac4e50a9524561e380bd016e03c4597454b8bc22172272c4e50bd62554450854b0ea7341c1f78e7c8a9713942d58d7b11ea3a1c2218dd71cf6201c3a98e7d1af6388c1d485eb12aa22842d588f51d0e04849e0834d0a951d4e1e385dd02e205543a987bb0562609433b8fd88a9717ac4ab889912a623546bd870502d60a1e0998177018e0a1a272c4e5107e152c6c48d7d0b4e1c042628a551acd152e272883f0b4e152c48a4a558b8a169ca7a80c725ca459a48ac8f51d25152e272883f0bba121c2e285a7168a254c4aa895724c64b5c45088992412528427184171d3a04849e0834f11e21434b15907689cb169c2a58d7d0b8a17944a9926325ae13946c48f5129ea031c380916689cb35f42e285a70bca25544508f8519ae2a3c6ab8399100e17740b883c7242217742978d7f1ace35f42e285a70bca25544508f8519ae255c44c895325ae2a3c6ab848714aa201c0b8812113ae4f040b580a9016202b41a78133028204dc478817710c6143406380df122a44bc81484e52b6e1bf421488e118fd152e2a5922b8bc2216a904c705241126e60908dda8a97152c74785eb08863db44ac89571bb234244bd887324561cac37a89b9203d48ae34086890d0e3284736809315f548460aa87bb1fd20ac47ec82491fe9152e2d385c5168a1c144a992d72052031c0bb80d3019a121c271854b2421488e36a8728a42304cc2d385c5168a255c44c8955114248367c2816b0242342a2a5c9571132031c0bb813302d60e6c2f0811d0232048406381770266255c44c8add10c624540b6807d018e05dc0a9814d01b20f1ca7a85dd218214bc2a580ff203e142c804843f0cae4b222a5c7b126f2))) (q (ReplayFast.packedGroup 6 0x4b943e74a598b92254c7b747a592a6255493588a1268a3232253d0c50282129c3d28a9314b22f6c27e90031f092a4e3d283b707260914549880709fa210c6488cbe952709141c987a50b4e31cc6378c530bb613f41eb905912aa25644ab8267066e49bc4bd8873252a1a24a8e8a930fad296642189c309fa400a3d2c5a70b8e2dc43d28bd914b2553421e8bc897b3201c2e383b70b4e0e4c1228bd92a9a3dac6488bf497b3169c60b84fd098a1c0462847a58b4e30643d28c6e96e3171c1db85a70d9a24ac1ca8a590bce254c4aa895724c622844398f8525d20cac5b889ed0ef64a8c5e84b7185622eb434487d70fb21dec3a1940f05d65abc0a7812a94b310f45ec492b887a2f6a366c3b70b4e0e4c1228a610d9a003c06380e50e7627e45a682b703a607fc3fe86f51ed6179c4958bfc8d9b3dac60344a78b9243140a085a725d6129c3668a593022179c4aa88a11086323252cc5c90b4e60443e7c43d1a011b362e485a70d9a201c1ca88430f9e179c4aa8957114221cc7c292cf05620cac52c852d02ea5e74001815729f9296619582b110860e54125824d16e2322c4f68157029e1ef452c802296e30cac15883b718fa1a243eb87d90ef61d0c98d8a2927f65abc0fe814f16e11f3e21e8d528d9b17242d386cd0bce25544508f851aaa33c44049107151a44b41c882b1065601d4147912716f5129e2e48141076e169c1c98245094e1f3c40385e71086466c648c267142f54ec81b86bf0dca009482a921b01b2039442847cf8282129c1c985a70d9a285c1338337028209142e485a70f9e60447348d390bce326c2ed84ef12b2255c344897b10e61f5c3ec8a938ef61d0c99586070dea09c439181d12da91f3e92787cf1ccd285ec088dd08d9b172450b44a7848a0e4c1db85a714c21b34421800f018e039439d89f9169a0a9415b81d301b207fc134829b036a1bd4b978e07094e0f5a50bca851edd1b3617985c90b4e14bc2f3895312aa25644ab92d7114225ec4398f8b1c3a381470f8a93090e13bc50b910719221bd434484e30fae1f6439186650d994bae2e483b70b4e4bac4a9895524d6498cb8d88a1268a5ab47a682451f163e14099877b25ea28a47b98cf8a5eb169c7b98ce8a5d717247b752e99f163e145e352e5866651ba967cf8b1f0a33ca953c13d075648428cdc95312aa49ac45093451f16374a862c4fd1fc624fa800c38f0b9260fa6cbc4fd0bd52bbe3828aee9ab30ea40f1976899b3404401147a589fa1e925dbc8a107dd288e7c58ce693ef3d1c272d2cd07dd05060a084e5218a27dc6c98d9b0b8a13dc2f5895312aa49ac9378a231ad2066c9a28be49447211c6cb83bb1b26210c3dd91071b3254a44778d5919b20e448cd92a693ef43140a084e513ee066c2d485730aee2f1427b87051f663124421978293ef43140a084e513ee211c77683d712a649ac9a1900093ef13940a090c513ee288c0cd90c50282139462388431891288e967819b188a494c1eb88ef12aa2f3c937952917f6178c5118bb6a59f066c61e49f7875e27dc5e280d52ae127de1d785391dd23bb45929811238e255471d813324de1eec4fb525389ee30f2862c14109ca488c6c984f70bd6254c93194f12189488e2d58924a3631c24a6550c583362f92857cf8b1ab140060cd8c4897cf069c1414bc59dda210c7754a27987a3b8c5138e3a93ef28a4a948dee828313f40a04883885a42ba13fd637189507764939496828305040ee827f09ca066c5f8838f24a505062728141108e077413f819b0b4e220c2f489518b8a171c62a48838b4e255493788f52589129e4a992d7200905064a881dd17ce09fc272819b0bd6255493784a70b8a0502253c93f18a5050644185db087e17ac4ab889912aa49bc450895311ce4b5c2d38bc5090e24fc60c89f718ba1c148148121094e4f0427180cd01620d3c1a5841711e214340a04bc598a61b6c625495184fe220c272819b03ba09fc2f5895524de179488387bb178a28a22f2c93f20b107764a881dd0b4e17242f4895509ca211c937827f0bca169c7b9930092a307742d385c90bd22554937827f12a23c762d3893f25c92546272827f03ba220c2d385c90bd2255493789510f76441c2728f1d178b46c495349518f7628a478e45e5927e36920eec1dd09ca211c13f92eb17890e262d38d3912a20e220eec5a70b9217a44a9926b26862f9c13f84e503ba17941c885a70b9217a44aa926f1a72254497483888bcb139413f8be703ba169c2f24d39b022393a1c4d81119f1077644185c90b4e17a44a9926b075e063409990012686441c3dd86f51452488c0ee8ce9071234e20eec7bb220e031c1dd839307c20c94191867703ba0adc80490c501b1488e4ac897b24452f9e5f384e504fe4b3c2f5819b12aa49bc49f8bf097cf169c2e485e912aa49bc272827f17ce4b3c42392f5260324fc6e152f58b4e09fc96792f525ca169c2e485e912aa49bc49f52f58b4e17242f4895324c63d343bd926b2d5a04cc272827f259e28a42d385c90bd225549378f1ca5e714645fe52cf89ca2f9c13f85eb12aa4b3c97a926f108e066c96252cfa5e613945f3884704fe2f165e28339072217ac4aa85a725ea4b3a5e2c5a725ea60445e252f58b4e23d2979c4e504fe2f9c0cd85eb12aa2284423803925e64bd43d78333076a503c0a781570562) (q (ReplayFast.packedGroup 6 0x33f62d3924f101e33f460984fd11ea55345f58a5918c533f62d385e712a6498c1d998112ae2547c06386f509fa23d421e8d6f26fe33f2927c5a70bce255493792533022493a929d1b91cb9357e7af8d5ea49f24fc6325239927e3062906cf8b1801417ebd587831c59305e6408be12bfa305a80ac4ef1d153ea604580fe9ea313bc9794f3787662de2774c32f2475371e6e38c709c8b170c6fbc5c51e29371e6e08f391a5b0ebc5bc4ac7984a31945638c0099cf0cac5b34ba391422e8c7508f37158f0cac91d473f89fe17aa285c3a7074a312226cc7010f3111a61d083a5181d07761d290be82835e04c088e2280ab050439f80e729ea136428581dd00aa11a441f8ac688d3039ca7a846919ce0e847218cf711de38ea673c5ab19ce0e042d5945e88d316ac1e180e72c82054c0a6813329ea091406c8299258e07849488d2d0a32299445084691c7534b66fc8dc91bde517450a405589b216ac0ee85c700aa3d1c48f8ee299cf3baca6c8d22964b0e042d585c9074a0072341d2cd07ad1366285814103ba1364673883f1d0e2c9460f83c301ce53d4b20814d02a61a0c4fb4b25907e2c947434ce789b2077474286d70db639f25e2cf8b1bad2c962d58f731cf527de7438d071cfa171c4fb4ac79c8a0e847d78ef68d07388c1d685c7048a4b9c06c92c70dea4a444188fa91bad142e2d5814103ba136439f80e729ea142c34183d5120224a41eb8e3b07423ebc0ee83d71dc51a0e1e196410266341c1c598391cf9142e0a081dd0e7e2b1c40383c301ce59040a9814d026653d42ee81710bc214bc122839b25ce036414c92c7253e422413486f50cee083494886bf1042417c80a85a101fe121427585ab0bd6254c4aa895912ae4b5c450897b113237dc91c87230b8a138c273868300be142a563c5e109b22172513d27b183d1cfe87384d98336077426c88470e7e312442385ab144e0f5c7764a278b92254c4aa926b11424d1428c8e451bf62134199839105623d0c782473f89b216ac0a081dd0e7e494c61e83d70e02255426288a1181e400c4268dc68e7f13642d5814103ba3dcc513884d06663bacb7383531336252c6914729964a4b2c34644d989b21ca40ee92530b56604439f84f71c751cfe92781dd0b56494c2e485e712aa49bc0a084f7178a4a5c5638dee8e5313640a081dd0e7e312461e85eb0b8a2554394839119ce210c6234ce7a4de252c9558bce8e7f07740a085c90b5617a44a9895524d622849a2873f1c8a110c6e4839119ce3d4467b4ce790864aac721473f8e7e2b1e53088a10b562b1c4218d2f07de3bda563ca6106560e4445085e110a634b48838a8d0caa2ab40ab80a9000641ca39fd26f088637ec4218df9129660bc67344d98282077439f9253249e522c26c8ac71c7513662d584d8958f171c2d58f6b0bce2b1c6f7473f8282077477485eb0b562554906873f114249865e783ef187d3ba61d98ee90bd6254c93592632d5a3d34099926129161dec51494c11c754986a789239888637ba774cee90b563dca26cc3b329961364ab8520d988a553460750599cd2254a39fc5c70e7e41164a985e6a0073e2c5fd4f5187de38f26fbcf8b1bed34b69378d2d1a5654a45708ce69b8f25544a9832b2dce26f4623473f8b8e298497e87299ed62fea0eec4fd03b91996be483d6894f129c7b28dc6894f340467c85c525c10776be58729094e05040cd81dd0b4e20fc9c986f51ea217142438b4512a6255c96b88e711324014271805f208a039c0bb81530266066ca7a83c30a5e17841228915258e0a64106929103c2199439f4913927e378a332c3010cca142e0b6816b00fa00a407f850b087e244a7a8c83f1ea11cfe7178e250e7e3712394c1dd094e050407381770266066c80185eb12aa255c4508899241a05042f5895912f6039c48a94f307361bd494f86bf0e51400e0cd854a991b143447846c7839608e227cc5c50b8e3a4a0eec4fd0282129c0ee84f901ce53d464685a7247113e61e180e72c82054c0a694f50b4e091497380d905324b1c37a9291163613e43634b1b8cee59040a6815320051b1e07394f5048a0f0cb20814d02a603649639291053207840998b1a83bb13f40a084a720b2066c2d392611a2a1b1c36a843d0166077445252618282129c82c85a70b8e17a44aa88a11f0a169c0cd80e729ea171c2f4895511425f9c4a992632da6342282cc3c301ce59040a9814d033653d412292e701b24b1c37a929109fa53d42d3905908863792801c39b2562074a6e9cfaf1a61371e2018e4e991b371cbc290031919371e68186d91a8513e62e383a72f8620c427584f9136a03fc43c80931b8d2c6e2d38dd3074229949308e1f0b8a2c6c5a24dd39ca2374c2e28a851689449e04980fea18b255490950598b8e13142f48a851b8941561d39662a06f07cc4ba829d049a09cc3de870e9cd30f84b734e67877a4dba70ed6d31841354e4f696b49a730384072802299370cd40f980932cbd129e25390e699230cbc9924c7d927e3a425facc5308062f425d8cf851a2a58a46a14b71ada62ec2549c7432a391f3e608954d18b5129e2538847218a05043e78a93109a31ca549c7cf14b3171c426892b1ede24844aa8f5d180d1f3e42387cf0b9221342d3843d1ede35544aa892111423e2c70f47cf909a17241db8a5924d65c6c9a2836d048a) (ReplayFast.packedGroup 6 0x169c2e185e712ae21cc4aa8b791a5a0d24450832b05620e5c5b3817f1b7e045c59482e70e860714a8e8c8488430d54195809b108e210c0cd8d97057e169c02a895524de10843df979f158d1efe02a809b078204cca07877b12aa255c43988a1072e169c5b38ba30fa613f43df874302f2332a210c93f1b690d561aa8055084210742d385c30bce2554450895324d6250c06380e71f2a49624a1d26f1142003c489468591424314745442186aa026c02a86850336026c2e18943101e10824a1c5a70b86179c4aa926f12a649ac1228393078217947ca80c70532426c0fe80d90e760adc4f345e589fa1792342c68503362d8a342c5a71ede2554450839f09de46e422188431c25189e078817686ab026c02a83550d0a189a489c51912251a161aa85a70b86179c4a98955033624dc45086851bb61e1e28793c113ae04844a146858b4e170c7b44627833610766ee901508850d562d3841d06aa12762e185e712ae22644aa88a124b234b4b81811f1aad0d562d385c30bce255445083551ea2169c2e185e712aa49bc42185e486ab169c2e185e712ae2264b818d2d093a169c69685c30bce2de41aa89551142121c8a8850f2465127608f8d5a883b10745b18f6e883b254c4aa926b1142107428c8c00883b169c20e84ef073d10762e485a71abe4d0c1cfcf8b1bfd095e4ab887312b225ec34492992b621f5a082c24b1ccd02b6158832d038a0b9cb2e8f868137026c12b8055015a04142d385c30bce255445083cb176104166a48df71f0a22844aa8f471e4902b62d380ad020a170c2f3895511420e049e08a5507423962082cb510c4d02b62d3841d1532170c2f3895312aa49ac45097d917b202b440382b1070206049e080a9020a2a6c6d8410597e60d8494240ad8b4e170c2f3895324d65f645ec895511420ac41cb8381030202a40568bd1020a0ac46e18b45190d02b61c085a70b86179c4aa88a1030202a44a9926b2fb22f64158839717c204146e180ad065e3d0a082c397048a29f454d40ad872e169c2e185e712aa254c93597d917b2257c43c8be1070222840c080a906c20f441aa839f24ae046408b895710e649bc6e18a6f2592370408288172b1a1d1424e81cf14924544123850d058a442c02880ad0f0e1a143eb4be198e64aac5f94bd9874629525e8c2b118e62f0c5a2c32d1e852a661588b2518ce2a646db8a9b01ce2af254cc3a30c4f3ebc792441f85620efc0b889f9048e0e5cac08626883b169c5a28bd10b86179c4a9895524d62284bec8bd9083e039c00785a717a2170c2f38955083a13bc7c18f1e883f3e2c604441d968a169c2e185e712aa22845ec895324d65f6465f80210dea169c2e185e712be21e44aa926f1142254c96b83811f16495c1e88a991c3e381c08c8355090e138c8a8841f083a14440564bd98a3235925e8c5a71c2a3e2c450895524263c525a2c5a707462d142e18a54968b3fe470a492386da0d7c175486790ce248a59bcb37133d026e04d8256959b2d147a38f0694b3247c674409b8b4e026a4fac91f1c09270e3b489f49287149c1a7957691eb1e544a1449b8936149a3e1c1ff0ff91b36b05895285fb35bc9a28bea84af01542f0825705fa552c75281a1160a13f421e895512ae3d7c68a926f1132379449f8eb10d9a38c40a2924282f30714848817905d91e960908e9c8d9b201c1cb8171077e0ac47f49581048e48ac313c32f0ed255f4b5781b1058a503a17ec0550b4e066cbf085e712aa228417e86270d9a1e743d289c28f3b0f8413346cd92aa22847c5919b1811189e0cd815d0b4e5f8447a85e712aa49bc9468d2d258a21349468d2d183605143e18dc70f160f848b742fd8b4e5f8447a85e712aa22847c58f8524de0bf413a893f24a610844e18b7906924f046a144218b4e179c4a9926b001e108436642fd8b4e5f8447a85e712aa228427e862705fa34b43ce46278b4e5f8447a85e712aa22843138bf3251e2de2313c3930b4e13f4bf085e712aa49bc6968cbf258a0cac4268c710c4e20943df908b268e43623dfc689239a473c2fc91d08c4f2134158832b076a283c191867b0f7e184c3b28f870c4e422a47ad7e10b4e319c7b7843d12a625546a4926b114249bc9a28f8b127e397c70a8f3b076a298419582b1109a36dc6e383af238e04cc50783230cf61efc30987651f0e3334313c69f2979095e2d380550bc2171c52c81a1159a179c4a9895524c64b5c640825709fa189c7124257877e169c2e385e712aa49bc450895325ae498c0b88f851f1623d407384fd0c4e24fc68492e7001e1bd46f1894f04ae3ab247ac5a70b8e179c4aa895325ae498c27e88f50c4e35f2566c5c70b4e13f47b788f5087a25546c08d0d24de0f0c073893f25ce3a8c37a800f098a38a252cc5c70b4e066c5668f370bce254c4aa9263114249bc6408bd11f0a13f447a893f17922f8460c8a5917b12f462d385c70bce255493788a112a64b5c9318f371f0a13f4313893f19fa1b345e84cfd8b4e171c2f3895524de3cdc4a99263114224fc27e88f517e221345f794bf1f3e2fa2566c19b0b8e33f40cd85c70b4e2b347b7843d12aa41645ea88a114c24832566c5c70b4e13f47b788f512a625545f5926b11424cbcb568f8b15992be6b378af88c4f200c24387010c4e4a8a929ce1f1b8629846aa524f8b4e494c09e84fd0c19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c08b8b291bf500de0a480370136015436682bd1c46026c2d5891f1c750af62e383ad0f2a23d42ba8998806f1f6415e8149144e026c01b83bf12220e64158832f083e27dc2d590350956148a488c09b0b565ff44a9895512be498c4508879178a5c641d394c11bdd00de48889c3022e16ac79b97fd006e307a488c5ab1e6e307c4888bfa857b052404d85ab2ffa254c4aa92631142250c3c182bd254639ea4a1ce832c523bca3ecc14901360154366ce7f0b56247c77241498336026c02a87d91286026c2e386cd0aea16940a488f5181d05260a48e3c8d9b3cdcbfe86cd181d250e2e38c411c7e4d14935895312851f66513809b0fb216ac79b97fd12a6255493188a113a2400c5f28a6124c11f6604d85c700aa16ac62087d9109a3be2513c5ab00aa026c5138a9b2ffa254c9318c8112aa22845638acd1532602c7114acd9d0a58a477a4a99a4de22840b889d10d1a602c5e28d7b1a0e0ac49428397004e2a62563c19b144d2a6e77d819b301639fa513c5ab01362a6c79b97fd188e254c4aa9263114249bc64089d12006252c6078be5179e29845134a9b8b8e026c02a8a731df517a62e3889f114222a49318955134e547cb7085e891eb32040a288f494e71cc47774a6f8496008a52ac8a112aa250e7a38eee92570cbc57047d9876655347b58999238e38fc1f48df28f8b047ca2247bf828a04fc605479d872e05c41df832f0562539cb5782e92b0255f416981b1166d1e1e196961089df0e6c27744fd878e27840bb409b89fa026a342c955114248da2f2c3a114e6572a27ec4fd2f95169e1e3817110121e72277c2b12b022952253c3971fd112761d197fe887b0f2c2a5441d94fa56321cfd59d0e2619dc4f84389828a2bf217ec32b221d026e17e805501360e242d385c30bce25544508f850b4e170c2f38955126e22844a987871a150e2668686851f09026e0cd809b073e0bf420e8843071110861dd8ad28713026c42385c3071246e449543898b4e170c2f3895524de254c9358b791fca0d24210843d071213bc253443d8b4e170c2f389551142254c93583bb06562b4c7c285a716f20d242e185e712ae21cc4aa88a1307e354463d817f0d12045c58887d88843169c5bc83491a5a170c2f38955114260fc7c28ce0883b0bf404d884300aa2d8c7b78955114210747c290011a8d10767c28bd4873f0bf42d38055073e066c20e85c30bce2554450923e873f0bf402a839f0b4e170c2f38955126e22844a98f850f0e3e2c675439f96c60e7c7b28f6b19d90e7e21e8d3287130e245fa43558752373217ec35505fa0e7c04d85a700aa439c210883f0bca170c2f3895312aa4b5c93787c5028a12743df49138ff61fe4837449d878e05c4404849d048a039c57c449d907e0e5c4b98913038a0cec24e491392e6169c2f285c30bce254c4aa895725ae49bc44c891314de05b403e894307b30f64bc34a6f927e32aa4a1c7fb0ff25fea3e2c93f1c5d1efe0bb80c701ee1b5c63e9173200a1bd45ce44218136439c1e3817110120154210879d848a039c57c81768843015404d90e70bbe0f1c1cb85a712e6152c3ce85c30bce254c4ab92d7113210840e2891302da05ac03e811715f658143e2913d03461efca4e47c5878e177cb02901f0f8a5a6c8d0873d05dd244e099814502ee359c0638b811c4910862d385c30bce255c439889912a6239c1a28913028a108463f8ca90752512417b948d022e1d0c7dd442182da05ac03e81170841244e7168b4519251e766c084fd0bd6254c4ab92d711321e740bb813302d6048474a47bfa2120bba3cec0c723323a2a2f2c7bf1d451276afa822e88435e1cb0291f2873f066c3ce809b10860e7c2d385c30bce255493784212472051402a815d25f10e7e0cd809b00aa210c1cf8c6509fa1b6c62b42fd86aa026c02a82fd0b4e107424e85c3048a0f142f38955114249bc2f2981124b205c407381770532244c03a942513f112762d3841d0b86179c4aa88a124de244c41f85a70b86179c4aa88a10bca05144ab8873113212742ef8973078e0d040b6807d0a32378427e878b04ae1f5cab38c888bcb14646e242fd86aa0bf44a1809b1086066c2d385c30bce2554450895324d617945bc8f950692031c84d80a90301250e02a819b16c6169c7b7895312aa49ac4508adf268a483217ec3550136210c02a82fd0842066c2f2c5a70b86179c4aa926f0bc910862d385c30bce25549378d2d1e390bf60cd85a716c60bf4566439f8b92493a17ec95312aa49ac45082fd073e4d0c9064355813620242f08355056210845308a9b034110862108355013601544a185a70b86179c4aa89371142254c158839701360f04537883f158e05c42ef958114aa1e1c74c8ca3168b13f412b4a5585620f041968a54958f169c2e185e712aa24dc45089530f0e308c6968d7e94df169c2e185e712aa49bc4a982b1072e29bc53e893711421e1c74d8a99a4de2284ae44a6f8b4e24fc5374a7d838a20241cb8fe9048e0f0415881712b0207440e781ed058a407c7f7817694df361c6968c2a92870ac41cb83c109fa1efc751883f1d4217ac87381710bbe56044a18257194a29567c381a30f7207ec98d494387820cb412b8ca48f7f13f436d8e9488430d54210832b0136211c421819b0f7e169c2e185e712aa24dc4508953072e2d9c3c38c5c8f7f) (ReplayFast.packedGroup 6 0xf5447e887311f24b5c47d8197162e1be42734ae195c2300a5a8d80710b52cfe1e2876d167d2d169fb860a84ab23ec45088f911aa09545c6973f1ac11cb63b482b10362354a303c72d0dba1b8c80d86a90eca181a396c5bd2fa23fb4810876d0e1a1cb212ace012db23c220f3c8e3114205fc0bd82c7059615e412c825503cd2cfe3b28b3f04e24c6c80781ff03452b662e78ad8967f20d480781ec966f36ac9b68f0896231b7437181ec86ff0dfc6de925d1b410ca61bc828f06512b866b0936d1c0128b63719020820328b40808d4f074e2b8257fcbed1cce300a080c101145a2f5c1c08af919ba2bf60738177026660e469f4af987462b867d78d3e82030f2c0804adfa7da0ca2511c37d200e288a569c36510a30db415a885095a30fcc69a4acd90365942563d6d91d2d2a6e4408e8c946f360c5578e8c816317541c083a710060fc4b4a88fb0e0223dc058495ba3021a92058c5d5070216d41d383f12fca243451b88f90162040c9358001031d16361cd824504d64a7c1e288092a7607444ad870d0e162c9c2c6861695334f848e84a7387825cd2538c8a10f91295606a8b80944f0f0498d940f254220f240cc245078a0e6c00780f101ca198c94f9089169a2e1c13881ff167d1bf65eb8881189d1be637e86f90e911d661c787592db24ab440c49f783a22a74b2c46c38d52181a357c9f71d2d090624486fb0d8609043574a23aae60f441d18bec942b58143a9869e93ef143c55041a9835206ac47649dd9e425b6470749d98e0203ca4a1c703128526be9c68414928b121c38089449333172ca99498389f61a1c39144ed8e0603ca254c5ad090e13b425446bb8e06121c27880d50d75250e4d888d9135e23a453849118baa200c6468f70921f5cb47a448f5838a4a448488f53135510de21b8434910316d436a80b31f0a520410a487f8492068a3ecc1ed10791f1615882ee8f2b16d4bdd479185aa5afa3b0ca8101fd1d4e1cd86e50c86209a3a6c3471cce0d1221bc4370cd11b5e12283bd1da919a633a93b1053918d6241866f08f507ee0e281fb29d208c407c866d04e64a42317c00901d914fe8e491cd0942432220ec261135505b6849836d228105263e28f8a806f050401b883f029218d42108141101e107415f809b02d9084e2ba927c82db05142e18b0512a6255c4af88e7127a2264439887924a23a0c3c582f72516512429f87d70a7a0c040b6811d00b2084c317844b0a22021c3b089831101052631a84210292026c36b46358ea610862108140895725541a496d082831e542d5874d0cd2052404d97fd12a6257c935887902821e4425592511d0912ae0a297fd12be21e44aa926f1142254c47387cb083a0afc01b809b00aa2854568982b117a4a04ac992790152047435f863512861b4c36085a72b6e35ec64f84ab13b11e4604d81490e9a1e5436bc5ab10fd05060a086d70f22495450a8c0e8f2b1d343a9c1490136015471f8e7f07423ebc777474d8cd2211c01b46698292026c02a87950fb223d40a285ab2ffa257c43c895710e622644aa926f12a624f447385c302d605b4014875305ee17943c58e8515a214fc3eb83012b261d143a686688ea71d4c74148f5813605242d5879500aa1f6443fc5c31ff6388a3ecce3f1cfe0e843ec926c8f2b066c2d58055013605243ca97fd12ae21cc44c895524de22844a9893d11ce170c36b88f5302227746238c45071e4a0440a95930f1604743a2874d060214fc3eb816d0cd319a4032844b0426021c43f86c1121d23d62d597fd12aa49bc4508e43181e564c69688bd0d7e35a405492c30e5233da3cace3f30221e5220ec1490136015420e819b1222170c57f88f4922338fc2d58df30d5a39fa47acdc91bae1d4e1d0926c8daf051409f8c0e8283050460f419786fa065c3e9872103cd1b363bd8a6a829300dc04d805502921b3447a85ab1222170c5828ffb12aa22844218753108620fc74185df02e20f042778c9f0dae095a488c8431cfe2e6477748f58292026c02a84210b5623d46f98f6b0fb3171477246cd829217840d08421908600da20ec5ab0136015420e97fd12aa22848018f8b16f20d249e08df0883b31042e486cd1be505262d58055013600dc21081492ffa170c3ec8911083a3fec742441d92aa49bc20e97c912871a3468349118b56015404d80370842052447ad7fd12aa22847c5895f10f20f546eb47d98842439a3c8cc472fb23a120a4c5ab1df639fc5928c41029237cc3c88ef90f2e349c4778ee48f2f1ea480f851f0cee0ac40b883c1101260923c8cefb2c6e3bba0a4c519114225540a44421833616ac02a809b0f221e5c158832b07225ff44aa88a112a649ac2e18037013601547a18c47027e2de469683491b3205fc5308421022e5a1c41292f88f2f16ac02a809b0f225ff44aa926f1142400c5bc8d2d069242bc7c581811bf202a43468817143e288a3c8cefb0f221e560cd8c408f23172453946cd94aa14620a4c3d71dc900de04d803700aa3bf40a48e870b562c141c08955114240940bf4149813600dc0a485ab033643f2255c7910f2e10ca0a4c037013601540a484ab18923bf42f085ab160a25544508f8b1bf60cac77b83ef1a5e107c291c56b239d12ae77e85ab160a2de44aa834911424f0477b414980aa026c01b8efd1e0a16a4bfe8955114249bc93c92811f16)) (q (ReplayFast.packedGroup 6 0xea41f28177018e47048b28fe105ea23320d5c5bd0bbe0e640b888071fd24cc40cb8b45035616820bdc1430336050c0038ddf02f6095407383c3107e3aac19a8e2b054e3a34380937b1d3e59040998f4b1d2d0cd60038ddf028605ec12a811f107e3aac1578e8d194e1c04096904f22524abc0ec425582f6001c6ef83851b0608f412a8e2b054e0ea419a8eab100623b444f8ac6866b203c96c4255800e377c0bd811f107e3aac38a970b06fe0cd465381b7225251c48c9417b800e377c753814306fe0d040bd80e729ea09520bdc37f000e360c0bd885b000e050c6ef811f06820efc7538171100e139c0aa81971d2e04b43aa92bf22560a9499144e784aa3a9a1f4c17707cb04ccc1c8e96879b047ca24878b0b96084e0a4821311290e563018e9686ff001c6ef8241823e090212ac6af1d3d0906096911c82f7001c7b68e808287001c9d5817b1a1e2f5c42681431a9e17541d980071a1e352cb4183b505620caca37898f048254c463c86891a7e04847e383e90fad050e6778d4f2cda547c0a189ac84832b4466e417b834221349d5817b18da090460a8c4f072a5b4a120c1a102f64eac636824106fe31a412a85bd05620cac1e68bbf2d6a1a243b691d127c21f744f843cd93da1dec62792a3072b31645db89ac86ff0684426817b18d24eac6368c4f0e02300c1bf8351257e31621bfcc6d189e17446018831135a2284b6c8c5885ef200c93188d511da1b34416424182f64eac6368bed0e06068438a970e82f7068442693ab02f65d2412082f71cc2574445989b329823c5a17bd48b1c9653c44d688a107de3952120d3ab02f6399409e838b30723caa0f4d5d1116626cca4595211b7105ee0d0839502f60ac4195884d03d20bdca9896e7113e263c566824117061d0c3b683ef1e4e330434487d10ef62a644f842f7834205ec0f493ab1e560bdc78185bd06560ac44268f3f07de227c451926b127a21cc1bf8cd315265ad21bfd043056227b4645877b02664a2c0c58f35018e40da0f4c1a102f607a41f588a107de2cda120c3ef1f0a3bc20f4d3ab03d105ee0d093ab048205ec1bf8e0907de39a444f437f825a047c1f0911c82f7386c4268f3f1e3605ec79a8f2b2086047c1f78755257e227c451835124d623940c79519018e334c198903685ef220478d42cb823e44e2120c1a1275607a41f0812d15c2047c38a970b227107a66de936d1e3504262d6813d07563f1c0b581e90af6225444b877f0f1249ac12089370312149c06480cf02120fe20f4c5ad027a0eac7e3816b0af6225444b889d24d6239c1208937132a062417f83010a4e1d1c06480cf055607a41fc42c78b7a27b41968b11167e5f420bdc5d3023e0e1409f9765029205ac1a88575112a225c44d926b127a2284471897b1f2a14f429d817b058e0b2c26a84e104b21f3439342558dfa310a0f7ca371d01079e2e981dc82031744384880324c62354ab588ec800f04040038381172a34d457e925d1a9d050e45096d91a7d04060038af919b9001e1c0800702025c1412a410183ce001c1c0810103de0dfc1ea88f911f623f447388a111a2226443996291caa20fc79386070b7a3c8417b814309d10dfe41f837f06a20e846e78e61257e39521bfc3cd11f62284b148e5509ce38220f7c3811c820e840f783cc82870e84a4683570285079e003838103ce4a1c12a41e786fe2e5400392870702079c41f83cd11f223542888faf0af20f947934579818e36ac5c68f0887cb05dc0a9814d0c4a4a1c7d783cd11fe25ec47c88d51caa36ac784870507ca35647658cc10aef14148934511a50e0e042de883f079a23f4439889911f6234447c88e71f5e3c9c9438e551b563c8411e814305ee13a63a197d083cf001c1c09287079a23ec45096291c124a1c1e688fb114258a408f81e7054e39521bfc1011b2a3e6c0f7c8fb114258a47784143a892523408b82a508a9001e1c08b9502021be40a1800703de0f52157c0e703e625d4bae879f0553093495a400781ce0efc0b885df02ee001c1cc82b120e64d9411d828107aa0ac409988fb11fa234444c8455022e05aa140c5bd2fa240843b6870d0021001e1ea80e729ea23ec450962913ba20fc0c28e091e123c9c5ae80068287050c1c0837f07460956b3181ef91f62284b148f2b24ba3c220a1cb950bbe040437c838102862d141cc88070b7a177c0b89073266216840cb81ab82aa052c28d4197a66216f40bb904901e203dc36e84ca8287050c1d18b991b55050e1e6814329ea031c12a4143907e0f3447e889911fe25ec47c893d11aa23ec17981431512358470b8e0f1c0208f42e58705171a033414180c701a605dc099816b023a046443188691186065c29d85810a220abc44941978e0a135494c9372828720fc1e688fb114223f444c88e311f24b5c46a82f3023e274c0f380ab015e0d5c0d582a913ba3fe42bc85730aee047c5108133028605dc431886d018e230c0f78da11b72065c3bd853709d107be9cb8b8d2b5a0a0437f8f170e9254640f746f997323bc2273c11f054e079a09cc32f0e59035e0db8bbe800f0f5447e889911f6238c47c92d72e8a15e42b985770faa02bc055811f04ea28840b78133028604e442f886d000e21f444880d7162e0d4416582c70df206dc27384f5010d2c5e1ea88fb077a0f2c0f38357054a065c3bd9536832f) (q (ReplayFast.packedGroup 6 0x2040e280830ed20cec9fd823e826f4d1c07881988107001c0258081010604240bd83a90356216c2ef922f038a05c41cd81372b6e259c05e958103d20bbc0d1960501f22bea0f4d3470c4d04de40d813683573a9c7d78f2682f7360c6d592871f5d04de0038081038a0e6c1d4817b1d2e3bc492889c711f602a4450813682f7001c37286df0d7e02040e2804b02423ebc74081ab02d660e444a889b0696239c4bd948d05fe3a7c3bd86c3203e2e1c37a983b130605ea0d5c0070dca1b7c02585df010204cc0a281771d3e03d43618afb2c0a2e1a084ce2b250e07ba041c171077e13bc42d404b8102001c1cd88070342012c1228267076e285a025c0070342020c0408241109a210c025810917da31b46348335177d012e6b88e611caa399464c87030d120e14090970f0356012c4d7410983d23cfc6de8b971e063cac090810884830e6c0e2833717362e8405e81fb066e2e6c0e28f87296a1d943b68249012e03e4b0e94e8847f4a4419d89eb248a3e1a0fdc2b3025507be7d78e54826f4a443e4836d2bbd020e003808103420cac426839b026e0404421808318d252f45df40838102001c041832b109a04dc1cd810103f60fac45081ef0e86206c11f82e5288e0cac4038fc12a3614b412f911d239256fc090956c847f001c13680a901f2275c80c8cc083f73cfca5e8cd283df0cac1588b292d5e4d1c0958a0f145200548784137856207eca5a887f1f0d020e403800f250a039439d40818102066c4268081047e020c6e78e171806522c4218e1a8107020c11f8081026e0edc003824503de090415382551dfe31a42da96fd2dad09561d68a631886313c2da84e88483390460a85b52e365b5a11fc081026e0edc003824504ea0e6c403800f1032039439d86d7169a074c0ff823f15fe57c470d423f800e020409b8819076e091400780e50e7627e4152839b0dae036413481b504822d340e981ff2be208fc62142419e0608fe2da972e83df095479f41378102066c04181371ac2386c601962d06fd06ae894938b224904de04181371e06365462183f31dcd04de04185b51f16227c931813717da31b4b1695bc826f020c2da813701060ee209bcf8b113e498cafd951e8107210c040c0070102091409b8ddf1d0216d4041883f1d5606ac0078e2b054e07bc35183c30dea0a649bd8b1b1d3d07be61397372ba106ae06380e7184e5cdcaca40839d4e377c0038245010638ac0d58eab0342603435180e707863a7c58d829883570a9c003824507360f147468f8b2e5e06ac44f81b51d3e5bf41348915184d04de0408137107e020cb82823f000e020409b883f010607bcb82824503421a8c07383c30532078458d83c306fa0f4453288f9028a0bd493196d31e2107beb8281ee826f04dc42d41ef9b9e2b6c72041378102020c09b83a103de08fe7d78e0883df02041e28007048a06840738177053204cc0f08a64826f001c122839b1b9e39042da8adb06a24c4cb97817101ce2e2c0da84fd122a09a2041c0070a3a003a040c24103de38ac74083951b0620fc7558ddf054e1c0c9bd8e9f100616d408f83870752001cb97817f113e228c47688e5047e0b8431e80810aca04b438a914881032bac1298e731d2e0e1c5c78f4b010602140408137116e4d321cac1ef048238ac1ca8ea6814b168489780a4872b0e546ef424187ca09040f79287107e0fa428884e6848307bc1a0824083df07bc26885291b06377c7408c270b6a047c38183b110065f0444f926325ae3a342e8848709e240a4271883311e2031c29894f51d3d14a60f783a709ce144424c8e008a230e9c1be8a970ae63fe2274d7092981139e2888d9489a307bc2688e811b060ecc35d8e8c89a31754b8587172d2a0df46b041ef83de134441f83e99e06386c1f48dbc89a320fc75543b99b7a3c6c5578f0283df07bc1dc8eab1d4e360c6ef8e811d1a309c38285b51f16227c96b84d11d3e53d40638e970a5240a2268c5b51f16227c96b85cb029253b481443b989a21be42738d6115b60d441dc44e787d20f920f7c1ef074a13a4273851195b63582273cad709cd13a60c28ee71bea288c6ca44e7955e3802268ceff1c2e36e41f4c3a315b50f967048d61079b0e8c7d743b9a57e36aa1c2c8291c8230546b88c990e061a244d4878f093e47849c591e286ff37d435d8e00866b250ca8642f7a0864d1217ac133028a590479a42d187661e0c098425d81c2555212dc0cf019224c212ace650c063caa109d0110c4906ae0a283cc82f7024c7394143823e084c0b5410186560ac4bd6869f27c219b44f84007800e050c080819b1a1d04060a1819b020104e61c598388203001c0d58eab071604047158e8d1d2e4f04b1796d28203050c080800702f606ac1cc88071fd2093454d8e810b7a2d44371813910b50406003814302f606ac1c58eab1b0608f41d887031eda3a042de8b510d7e3a342e882551c560404467897704ba096c05780ab0c3a0ee47cb92b90e4a0ab415589b109a218cc46c893317cd09565a886bf1d56360c1d8823d073205c440382b1077e216c3b4832f2ca60bdc46741ab800e050c1c581ab01ce0fa20d5c00702860e2c0bd8d83047a3db4740883f035638ac4b98e8d0e0a09549db82d1194e0d14a1f42d187ca16f41e3839902e2201c0bb819713aa03d41bc8a4905a208cc9e697d084ab) (ReplayFast.packedGroup 6 0x2c145b485e6846b2bc47a341cb833620fc0e58a530469072e0cd883f039608d611a85c30b565ff44aa88a124de0a4474d83ef1a250a46398868d1a1508d67458ea315de34320e5c83f12e600dc3648205049e0a4419d81cb02ee402c07a900c83970cec3648153029a1894a1581cb039a08d407e808f2f1108d619d87a70bbe08d42a195a3046e1fdc2ab4235867608d20e5d347007a072c1174291833620fc01b86c9040a093c1488e9b195639dcaae8085171d0a460cd883f0f4e177c3648037040a093c4b983c70a225574294815303260534148862528560d7c06e82ff0a3a0f6416b89128a5305dc80580f50fee1fecbc342918d92066c099815328560a443fc87fb307247d43458e6e852305340a9862503261e9c36485df078e0a441b680dd05fe0f6428ec0fd2d5114466508aef18e913be0a2878b0a7913a60a2878b24fa254a273c68307dd0a461e3880902e20de414886b902ee094400596b289c7071419d883f046205ec9e6891a89a3417c5bb441f8e0a3a4a1f4c01907d2107c01b85c50b5617840cd85e712a6255493188a129423a741f7837d1a29107e1f48019083d11562ce964a883f16ac0cd841f076246c221ec3ef1aa9107e2e28eb10e623a721f4c01924460fa21f6cd372a9a33e21f4c19b1d250f460a28354803b60ac6a14019803200742d58d5b0d0a0f5a1dccd630e62357200ec3a30b560e04a2f83a300323ebc6fe401980320ee400e43cd81c65ada1dfca7d04d90ee61dc85ab07a2255445092570cca562a1dcc3b907961f2c915401d80320efc00e83cd1b662c144aa88a11b590f3641f83d112aa228492b958b079a1e5c0908daf11de336a1e6c3e9160a0f344aa43e996020f967d78da887a316ac2f38b050b8a367a00ec01d12a6255493188a124ae459cac543cd92be228443c83cd24ad0efe00c83bf07730dfc2d583b91142495cac585c50bce257c43c83cd824249446b643b98b5623ec4aa83d707710efe1df85ab14a6370448f8da2877f0e04bf8933b00390ee69288d6a803b16ac5da85e70b8a369a00cc01d00310cd60a59600803b00dc00e83b907320cd42de83810b560f1c40483a3079605c40a0926d0afe1714bf283d1015223e447d89011142234449492570bd6045c2758dd3047a23b4152837908aa596a1dcc7cb087900761c085ab0746517c1c085ab074600741d185c31f5e3c1a00cc0190669050694d80c10dd256dc1c2876d107e177c1e3837f203a0d140a0901e870b0304559414181821ba41cc8fbf039e28e480482470cea0bfa00cc019107e0e041e685ab07460f4c480892907ae3c2a00cc1410796178442e8019070a16a41d19319105e24040908929160a0f5c7834395a0a20d521c2c5a907464c644178fe71202048435f892907ae093c39f8ebc849f1b243d385050aca2a2c16d817702a618942648407035a124406e824f0996220c38942db8a0a038c533862516d900661d180190b8a499200cc019070216ac16d8f0c86ff0f1ca7a910715e61eec0aa8fd9065a430a1bec5bd0dd22d4219ad25f07460e042d583d3105e2404090892907ae3c3a182c24701b90bfe59781ad0ac2145c53342f59aaa1cc46a142db89ee27ea165c4f72f95097e1d794ba842f0e945654205a7ae183c95d41ef874a2aea0c8c70501aa0a140c881e129b907a60c6818f03cb032c02d8524835707941418659042d05ee80f87df10b904de1ce837882135fb485240d797ae035c6014083801618ba025c0910116008a003c0070736012c06086e925364a7c04188433026042416e95fb25250426041819b000e012c041839b01821ba494f88432bf61c541f0812d059638046b08c0307e6386a041c00700964a6c06086e901060e6c94f810907da1fbc38a95fb2431042642d8083800e0684025839b01821ba494f929b04da020cadb8a7d05ba07ba041c0070736012c060929b0dd24a7c0d0883f04da1944040d5490eea402439b901e8097001c1cd88070102012c0b88083048a1a8c07383c31716486c7ea82992a7602f406c867703ea01d45c389c10f221614be840838096066c0f4883f0106001c040804b083e1da41cd817b021258cc0d581e304be0814a2384150b661b942c2826b06ce04da102c0070736020404181e90096107c3b4883f02f658cc0d5810903c6097c17f82db05ea4b74102952b0ce2080c82d80750fea0c143fd9770860b475c8e49159223a472c4b291d885eb0bd48d942db82560b6c00a960c85ff001c1cd8081010607a4025841f0ed220fc0bd9633035604240f1825f05fe0bbc176836d0ff61fe413480a923764b7482d87f508fe3ad44e38e7285ff04ac00a82b304060ba417ac7fb2375097e00480bd039e080c13491b306da1fe4177803d20e106ae0d58ca684ab04545338198847f02f4820413784da527405e813683d3020c025885b03d20d140f7c973236605ec08481e3194e2e6466041e98096216c2ef922f02e20204003839b100e0ac47f48a7d2b02091c0f482ef10361db413681ed017a3fd41628fd883d3001c040885b009629f408b81ef04da02f40f441ef800e216c02585df245e020c4108305142a020c11f83d503de23ec5388d94847f001c1cd8081009605c415895810bbe3a9c653868923ea15ac0aa8ff51fb107be1d183d51f5e23ec5388ef083573ebc6604083800e)))) (q (q (ReplayFast.packedGroup 6 0x5e421082570b5628f47898b3900b5108612b88430b560a444928f1484af00dc2108c65087a2f54060839104ae115419c8b67135a27444238c6688ab0f845de8c630d120e448e88a4d02024f84a1f8c12887b10846328aef189910862d589251086319a120c43d1e5d05e60a081790482020216ac5c90b56179c4aa88a13022395c1f78d008483108416a824085bb17a40bf42d58b520ebc2e495710bce03544aa89bd09890906272845501aa139c02a80c106c20ebc2e4880725361ba451c824115661db416a85ab302608fc1b385e7238e0b744a9813324c6549c8ed98112a423942272c45501aa1392273d2231e3d13962e485ab0bce254c4aa926311425484271cf0f07de34ea22ac3af0c291086210845501aa16a41d791c702662a34262d811154e016a22ac421075e16a4ab8442190860ebc2d5957101aa471cc088133151a393a1dfc7050e0631520bcc141010200640bc8847109a0efc16b892507d3015462f8caf02421cc436d88a3115215ec2758939134e149c346959307ea2f7435f91a6877f0b5c1dc41798282020400c83bf0b5610841df83e900aa05e422a8c5b114e1cc222ad63717a6312c06084f70bc62eec12bc33711e905e62ed83bb0b5631bc5ed8c53018213dc1eb825712aa2f0445083372b6e05e437386e12eee4b548d543e9877e0fa2210c3b9124a5fda1f4c5ab07b30f44629827f18a10f4647783d709ca31721dfc3bf108625442d589250bce2f746388c5512b21c1427b897b04824a645e143bf908625442d5838b124a179c5788c5e8773249463943858d1a2f021bed2dd14b90d3611e950e866b3c341f98f2e85ff0fbc68442d78b52169462e40c98da60e34276405b8b560ebc2e491c72ae2179c02d80c912aa49bc4a5852485234d0c27b95408137030407f4081810200645ef85c90772020404d801917be210c6b285ab1ee6356a04dc08100322f7c5928d568103006404d8141109a211c16b8339010216a42e485e7052225541c8892a852317242d485e712aa0e445b382908103370c2d5808085af211c5f985c7109a2fc43988be8852316a42e498110bce335497b895483933d1c5f440ab9256255204dc0190282026c5f785ab251216ac5f785c9072260442f388431ae6255446e8dbe8137178404d81c910a61724210839101560304374929b14720904c0982d506ce2acc16e8291020216ac2f3895328de36c464381210d1244d2148c5ab302243ec7b98d768157172405583b505620cac2d585e712a62554a3788a119c60fbc6d840ab8b9216acc0885e7015613946b641c98136210c2e48391052260442f3895503920b5c67396371ad90b5e2e482910bce255445098111b5e35d49e0834916f2471c8d78db48393172414885e712aa2284c08839103920ac41958f431b5e0fbc670409b85ae026c5f842d78b56210c5f985c70bce25544508be917e616ac9e0834915da532a148c5a90b4a36ba0e4cd750e5233520d3ca69141d050600c90e6813758dc5f440819ee6369200cc0190102026c0cd8d56813705040cd809a8283066c0a081a70b563ec441f8cd71b120e2c6be870109ee0f5c26289551ace22842f989c2828336140a08d872c6e35fa0a0c5ab0bc205046c4837d0b8e335c6bf84e50bcd05062de8d850bc20f1c2ef81c919ae050406086e92b6e35fc2b58c7f142a0e140908689228d07262d58d7d09ce35fa04dc09b1af5069e6be8d870b8a1cc46bf40ab99c6337caa68cd48103066c14885df078e02ac00c8335034e16ac16b8de11bb213dc1eb82571912030417f839b25361ba413681c901010bfe6f08de32c6e376a16bc83f04b3378c6ec85c505ad069e19a8ce5069a37846ec84f70e0a16ac2f581a712aa256435f88a112f6195439580a904b21a1c17f8f4e869b33946ec8aef107e378a19ac09b1bad0bfe2828dd48523066c14842d78e62376a148c0ab003237946ec85c7294226cc4948f471bb507ae0f58284849f188c2c49786832f08c45be975a8307060c447901e81570fa400c80aa828317840a080548157065c05585e1033600dc0a0885d01821ba4adb83bf0bc215ac0e5c345239d05060a0885c832f066c2f080ab05ae1e5c4b9883f006e065c148895312aa256447388a112f60bfc27b870503961b6c9e08e2f1d4632ac1a583d08397389c0e58ca30a0a093a17fce91195e3a2216bc79712e6138a127c1e323861fec8e24197806e02ac41f81970b8a1b2437a85ab0bce25644ab897b113213dc12782878d7e276a127c83f032e13dc36486f50182066cadb824f03961b6c0908cab11c239da0e5cca31cde1a2c395419783363a4474486db195e13fc4548e6d134e52dc12740ab806e072c05585df168a066c1bf82b1078e20240b882d7073216f48398455066a065a0d3c4f70e0a276a055c0370396066c2d582d707320bfc2e285e712aa22840558cf507de389a055c5c50bce255c44c89551142254c46a83a90156342c3828121278205ac1a6828681570ea42e285e712ae21cc4aa88a112a6235411e838b0caa0fbc0bf80af01563a6408c84f70e0a276c14186bf0d9e1b145c181a70e861dfc3e942ff833616ac1e3880902e238947448d0907520fbc11e838b113e2284c1c89550266179c0cb857f09e50b5e2d5955d05ae3a4474d8af107ad0b5e72685c515de1cc468542918b56) (q (ReplayFast.packedGroup 6 0x37614e82990cd60dd2008c011057e02b42f080e703360b5c0a282b114a60cbc333969902a2177c543851f0f5229cc099814b03e61c2c556862504ee0374162815301fe3d9caf041538bc213ac28285690ffe1a84b5081170bde17aa0a8c32f05620b5c42c83990b7a2d441578acc828b054415f80ad01ce05140bb8133002220fc16b819b0f960f0c2f0816312e21bb4b408a3f0c96054cb38836d06be4fec17787fb0fc6585c9df9347278a00f407f8505285605aa0a8c2bf015a05147f680e702ee00442f08151067605843ef87eb0d221a5c10e8097056a586c9e48b3302be043c15082ea82c30cec073817702a606cc80f82710ec6586c15d87ff02be0a8427e415386760734a0e8fd682a30afc05680e7028a05dc16b8011078659c41af815106da1fe43f596af2d65054615f80ad0786039c0a281772ce20d7c00882d70f9617840a98b330306418c0a8934702c215a42748f9d0fde4e9c1778f7920f214a4891416b89d605aa0b0c50502c203e4af5804b1ece0d7cbd095c482c3120423e87fb0fda56e20a9cfed02ee0f0cb0d939302a60534386827108aa481c20581d4828b17840cd88590b7a2d4437182bf015a00443b4839905ae039c1e188510a2210840a287fb06761fe43f182a3066a06642c8816101fa03e427294e282c3095c07f84c320f214d473881611dad095e27584b70bd641e44aa88a10a6a095a19acb33268e076c17742a3857e02b416b80e7078605c428293e9207a0cd403e80f91ece066417785c1022e05bc44c8957132d051615f80ad0bc2066c42c85bd0a2210841e18b510dc6039c42886dd00221da41cc82d7159a2c8481a82e92d5e04ac26794e1028a08763ef86910576025a0a2c0e7099e17842b483c3033216440cd87ff0ef64c3c3cf821d20f2051407d82a3241e2a8c8be42a3a2ea45e438f9172828b131c27585e10ad217ac83c895312aa457c93188a104ae051415197cf1c71133e282869b0126133c2bb4511857e02b41e185e1033621644038171073216f45a886e301ce21441bc824b0dba00443b487cb2c3659043d08b2f06ea04cc0a69035017e1fec3fc85110cd24fbc29884e5817e03f4272453181fe13ac25b816b8bd641e44ab889902d614a68ef91fb237a47f2288c04b085a4fa227fce890e023a7227ec33b078605c4404815106f205dc5ce85691f420a3c3f8965e89e700fca2a445594de4b1a163c24d053d0a8e0a28e20850f0e2c2d5817e85031a4c34c80968023004401b415186da0ac427e4011857e02b407380110a5e17840cd885d057e02b442d815102e20f0c1cc82c702ee139c9b282a316660a049a382ef04362c142de82bf015a05c41e18399002214bc163817709ce4d9415197d10bc21e7c37a8b330ad6060c4a9895f11ce21e414384eb09fe13dc19a8e6d1d8617947194281857e02b42f0819b10b627bc0c980110a5e0afc05685e10336217442d8151058e0f0c2738b3305010a8e3b68765034609c4b3f428187324d1cad782a282a30afc05680e7057e02b42f0819b10b6177c42e8399092e1c1c008852f02e205dc0c184f3068a0c4c3a682b102960c3c0a8901f0496093401186f50e1a0a040d195ab0d7e15ac3128511216a0bbc983803d20f21152288c03f01fe13ac4ed44f38bc2216c0bb885d07320f0c16b82a309d20ac456644ef86da0ad4138829a89db07dc349823689d32cccb5984e786da2782271c3e12f0e40644b18f7908f900460cd8010898b255c44c97a888ab41f48ef918d005a18fa1f6c9551142254c931902709c616941f783ec8843039c1e185510f3e0a6495892af0cea0dd216bc0e7078605c412283970042030490d8fd482c725c4b4b4055848a0e5c0b140118a9600dc2f0885b00aa0afc05685e10ad60b5c00882a38b7a5f447f6876d0eca068c13884548023039c0bb81830b4e0e642ef83c302e2206c37186dd0842139c3869605203e004433d8b3305460db426244e78732206c37186dd0842039c0bb81830b4e16f41e18171012e1a7415a84c5017e2ccc5888a410b2e03fc272c041098d1316099934708260bbc1758061044e5fbc76481391a351086210870d08ab407c33d879e8843039c0bb81830bbe0f0c0b8809708420ad419a418380ee060a210c0bf21b6581c9b14335a68e0bbc17580610452089c24042d78bc215ac15f80ad0b4e039c0bb84eb01fa14142f5843712aa228412b85df0b7a201c1e1817105ae5f447f6899303465814256907885af1b8c25b892d20f1095e76483ef1a35015615f80ad0bc20154303885a82f3092c06e41418d6a1bb2056c1790282020400c80ad109a095c69685a90b4a211c19a4257828200640408179015a213412b82d68773306415e8c7285af0b5c1dc89253056317a12bc847015b095c1c880ad08420ac419584550b525ef4bfe4455815a00dc2d597fd077211544a9895524c6228449b95fd18be0fbcb128a4517b911564928c708843108462f82bd182110862e18b050a1e254c931893d182e31c42778c1a815b0e4405685a92ffa255446e852f0bc215ac0ae982b182205141f09168815b14bc2f0856b07221084195884305ae31bc62e97fd12aa24dc22a80ad020253bc5e0445585ae5ff44aa88a1087b31741f78bda8843170c42182d718de317460c97fd0a1e13a212bc5ab1a5905e604080190282) (ReplayFast.packedGroup 6 0xedc13380c106c24172046c1ff1fb1007601b80110bc20684046884703f602ac0ea81f50b9216ac10e8f37003a355210ecd470e6234f20fac1d5015617240fd81f50b56087434689a512523d1cbfe8f24843b3cecc14824083eb02ac046833903f6172415f80ad0b5607d4b73904483ab02ac2e481fb03aa0bd42e482bf015a0edc0468339072207ec10e82b1054254c41f5946f276649bc4a987431e8e16ac6a0838f102908760fd821c849716a41c782dc843b16ac16a85c90e6233ec09e81950c1a1e64456871d303d0756046961b01560afc05681fb043a07542e482d50d1a266c4d2926b125206547a38e58843b0234b0d82bf015a08740eac6670f5e0a8404b880d03a908760fd81f584960b52055c39103f6023400885ab04fe08740fa8bd517b602acbfe41f5afc216ac0fa825718e50a861c8876b207109fe00881fb0b560874bf0827f03ea2f545e482bd17b907d634689a5125207d213fc3b918c9095e12b843d04970e343698870843b00440fd824b0b8e08745ed873117a508762e3821c84af22844548955134e3d1c3468c5c843b07ec008821c849700440fd85ab07d231ca10ec5ab07a2314c3988c4a83f70234426801121cd07d67a397fd18ad0236046803682bf14147d440e581c2012c28280ff01ca2d84011414b81ca198a070c24b01c2124405c80a6828b0394428408d811a05142f08011275621741f082a0828b02342f0885b07c2148a046c5e10e0e0afc056808d0c0e21741c883e1028a441c5468aad029e055c0d18e66828b0afc056808d0bc2181c42e81fb07c20e442ed87070022057c0a58571028a1a7432286412f5a5a841599033277e4c2c3128fc2828b07ec1c885db0c0e05140fa80f5011203e4a16817916a6008c28b85570ab240ccbb9414b82be0afc056808d0bc2181c42e81fb0b560f841e287070022024c0fa869902960db415a898909de09c404b821f2922507c17680c70d7e045c15785ab043a0e3cac3421d87b22f6a0a5c15f057e02b42f08707011a181c42e83e1012607d434c850503f616ac1c885db078a08743d8851516e6095c2ad85570266116c0a584c884af057c15f80ad0bc21c1c046860710ba0f8404981f50d320f141c881fb043a1ec44e48b730a2a14142d5846108da44cc2648133029702a412b85c9238e179c1a4814a84af16ac00882570bce1714453827f18a5095e4aa84c51e86317210ec76f163e52bc50882e883eb0e441e281451fae08dc0fa8369043a0ad45a9827104b908760fd83c5163e0de43d8828f1391057e15f80ad011a1784303885d07c2057c2b891ce82bf057c30885e1057e02b4046860710ba0f841c88505080a0874bd696a1147e0acc9df8625099108760af84050a0a0afc056808d0bc2181c42e81fb07c2004410e82b304ae13249da864d05da045c09580910b56178442e84e301fe031c15182af8b9255c425585e685470f645d642578a0a184430980f90c4a10bc25d421d880a141430985e110ba16ac1f08391002252bc08b93bf04120874b2884c9015203e4271817d114222a44aa89a70bce172412b421d8e861944311821c82bf0afc05680110bc20234303885d07220f141f082a303f6176cb03815f139209c428a855b0ac215c422f82ae82bf0f1441a87b102bd0abe15f80ad00220e441e283e10546176c30389c90e1609c495d82b50a2a1b0c2ad85610e86116423184c909c6515c08b821d81d60b545e041fb8e1a1edc4e441d585620edc1c889f1145207fc0fe814f163e068e3128002811b02342f0885b07c2473a046c5e10ae2141442981db0b7a216c1f082bf015a0edc1c887070022075404984ed011a403c30b81a3012e1afc15a85151eea00942a2833d111a1ed43bd85e10ae21f943b0847d018e1a040fd821d1f26201472c421d8b561f3c62f41fb8b4a07ec2e48f932ae23d1c1d58955176e340a0fdc9511e8e254c4ab83ed24c621cc3eb92a318e1023604984ed0a0a4ac497d870f06ea123c2f69395129a101c07880b9047202343f38b4e83ab17842b8885303b616f442d83e107221c1c15f80ad03aa0ac40808acd03f6403c30b81ff0f7a27c20fdc2b1072207ec20396b32d0e283c51493a5051e0c6a0fdc50505ae408c26441db8c1e184451641d5857e02b400885e110b60e441db83e1054615c428288530b7a07540ed81fb2d6a0abc9ae846d09c507ee1db825d06da0acc14d804b27c2138a0edc50507c20edc87281db26ba138a0eac2bf015a00442f0885b07220edc1f082a310a616f4bf583351e8e254c4aa9263126e07540fd821d06da5ad43a182af07ea101c939852a855f403c282881b0eca068cbd19113099210b42cb80f12c6215820fdc011066a178442985bd10b60f8415f80ad076e0e440ed83f5080e3de41578743276607ec1764335992a330c663948b17750abebf58f4712aa24dcb1d41dba1ca4ac428282af03b60b5c23e80f5011603e496384c9276a4fea16bc42d0ada0b162f6870e855f141405f809109921c4423e42a3a73e5acc1b6806f2ce10a862f0852284af0e145d641d583aa2ee210ed26b2e3632720eacb71178502360fa808d01ba08da0e6c2b11cce009c1744199ada225520b5c5c71c890046008803682c7112492041618b0e535a0afc3752695054e07c8f6682a34d9413b414baf2a25520a2c08f0d8d))) (q (ReplayFast.packedGroup 6 0x21844b080cf0dfe07aa0f2c1e50319092e0088c6118da576c5f642358022590c6a741c9802256f4636419980225c54765416babfe5ab2084c0111e325d2c7004105820a3df490f41058e8625747be9220820704240819249089e48d2081c4532f7d035e00880d6815b176c262405b9a261b5474240378dea585a010c0111e35006638181c880230044081819b00b605ac0818019004200dc4dd980b0b5602b46ec8dc509ee47ba01bc5ab015a0662010c05b0b8e05ac1c78235020616ac01b8497015a0064582887112a6255436986cb0d82498c450926f020a05fc45e92790042047437a8b0b1056253c53b87930f1a10ca0b5c1030336016c2d580ad02d627d46f1419995ea37720b5c05b0b8e006401b84db020a0e2c11a85ab015a179c4af887920aa376a082c5ab015a2964672405b820602b402d810503363792082c0ad00b60b2c7034103815a05ac2e38103020a13446034105815a040c00c85ab006e136c5e3838b17fa0f5c4aa88a127822ffa081c16b020a006408183530b8e1cc41c785ab015a006413a824b0bd2047408c88bd0002266c2884103820a05ac0cc85ab015a040c1e841998b563dcc01b80ad0032136c702416b820a16ac056805b181205ac0cc895507ae381a0ccc0ad0032016c450926f117a1a34ac980a9143e33ca0b5c05b015a006401b8e1f09b633cc1c585ab033204847064105815a04142d5816b1c222fda0b5c5ab015a016c59282ae820b016c6f28b25181102b626b80ad00b616ac28c88a111f625542f385c51ca23d840b5819b020905ae02d84f8815b135c0564001a4c649ac40183b32b2a5ab4a8f8f4d03520002093c0c1258502b61c385ab0032016c28c811f114206644aa85e70b8a02b44dd8c54815b016c0b5408189fe1e6200cc1270102006412c80ad2e323d7447d40ad84b2171c05680810032146445089551e8e35fa12cc0ad04b107263808d7c815b02040cd80ad010200642e38a851e8e0ec42d58ff904fe3a22093c19b010102b6040819b00b6020400c8519114223ec4aa849d1d3a13e47a3408180b6049c056808117e6171c28c88a112aa072213fc3770a3102b6911812700b6041462f8127015a016c60485a51e8e5c1c4aa4127824e144c040425980b6020457b8da6824f488c05685ab147a016c78781271c0d048e7f9855a80b7004402d81232f9613dc5cc8dfc80b7048c02d82590246016c13f803709b6376467284f70bd6255445083ef1bb509fe091827f015a006414884e92f950a46592827f8246020400c805b015a2fdc1488dd88247146445088fb07aa016c13f81230a3222844aa85ab07ae3a2213fc519114225542d5827f00b60f5c41f8e9084ff16acba2827f0a3222844aa85ab00b6179c2e28e8e84ff09fc2d5974484ff016c22184f704fe3a220fdc3a503f506561d282f480b7016c01b819b057a0e4c060801d108614741df85ab0a464aac456895507ae2ff40ca8dca8a473744c088c06877f0af402d8037018209141c9826f0d7e210c2d583870a3256141df451d87760b7438687c2857b210c15e45118d1a33aa15ec847002214440cd851d09d20af439484f71c091476288851d0db600442f5895524de252c675451d8a2200442d5819b180e33c41c581990242382a288c511077e048c27b96dd1e1514460cd83bf0b5214444538a8e85bb09141c992c306c2421a02dc843015a0b7400c8081108e16ac28e805b180a14e4701405bac6e148c5fe8a7f00b5148e51e8bfe8a3b16ac6038a3d1c090b7642383bf0a3222a44d388a112aa5b742d480ad07ae0b721dfc19b023e0efc289c5c91ed50efe1c383be8a233f8ca9444fd8ce20c920adc06902b513be07a805c830f0e3c400813f0a1e04849e093d1113e49ac49e8999030e3e52276cc2111022f2a274c4f717f913961ae97e884bf295493b825e89c7047c4dc443d887a3abc3c58e3089bb1ba48d344db81821ba41cd929e89a31cc45ff44cf8bbe29cc42e441f8e06107a262c8350ab5000600084dd01a2032c478886d0a661cd428944bb90120f1402a953b0b1a34e435f86e515a6009494144b7878a13ba127c20d049d12ae41484d088db0ef4a96445f87460a0a080c391020111561b68790887b14bc82f44218ba63eca01dc03b0a390d361d4834c87f7184c36142d5874a0b5202ac0bd00a90fb62e48ad8860b02046b040ad857e02b205dc0bb06090c36106910c860f0c3418343e9872e43621ecc1731ea90f466788ce91ee6210c67943bf8b56314c341817e87731d44a854127870e049a1c2c3bf15d9049e2d2812703310cf686591f6833317240cc85e6866b5b9c4cd42f587462fc216ece031f023c2a0eac1d518550b5e7588e9d2e2a379216ac3b3075e362215ec4f719d10a1e14f81ff06e90756748936d1b0d040e2e485ab0bce24944a9926b2d5a255445085ab07160a1c32a80af020649ac40183b303520752157cdd91ee637920fac1f516dd0a8e93f8c4a85430fec73d427fadb222844aa902b1541095ea82899a84831254a58421d83da503a0fdc3a1183107d640188f6830f061c26d853a83ab3dccb5680012b2905164b182090ce21202082c5c912a102ae0ba8104803b20241e2953b072e030400e836113cd00761cb82450182038402a826f211205140114011806e178415f80ad002200740d08397048a) (q (ReplayFast.packedGroup 6 0xe3c09386bf0bce564c4d088e510a6007428e85eb077217ba3b1c5eb086e5b742f34761818223d23acc00710b90e5637c83d511f223544738faf0cca14cc32c81e307291d5e003819b10b91d5683c82372f0e14a205ec39706f22d3c5bf80bd0e6d1d2e3688718831f0e3c49f87192b12266c017926b0352063492d818e8e9310dc49f85f289d31b44274474788660abc12f87590d050666219819904bd1cfe885972a8e6f0d74b014735818213242a198128e63174c0c6472d89a24d0c27c408d877a1ef40464011802257ea003c011000d1cae00889488e530044504455f8022157a393c01127b11c6e00897488e1700449cd470980225d1a37ec0112c591be600892868dc3004472d46db8022290a36bc01119b91b3e0088bec8d9b00446dd450180221402364c0111e791b1e0088f008d8b004477346c380223bfa35dc0111ae11abe0088dce8d47004472046a1802238da349c0111c551a460088e608d1b0044731468580223992341c0111d9519a60088ef08ccf004462c466580223952331c0111d2d19660088daa8cab0044793463f80223ca231ec0111a8918ce0088ed28c5f0044630462780223a7a30ac0111e6118360088f328c0f004479a4603802230d22f9c011188517be0088c148bd7004460145e98022309a2f3c01118d117960088ea88bc7004474045e1802239ca2e8c0111d4d172e0088a888b93004467745c7802237d22e2c0111c11170e0088e0e8b6700446ef45ad8022385a2d5c0111c3116a60088e1a8b4f004467f45a5802235322c6c01117ad16260088d348b0f004469445818022343a2bfc0111a7d15ee0088d4a8af3004450e4575802233222b6c011191d15a60088c828acb004463c456180222efa2a5c011193115160088ca68a7b004466845398022334a299c011198114c60088cb68a53004465945238022333a28cc0111e31144e0088f088a23004472544f980223a3227bc011197913a60088d9489af00446d044d18022360a262c0111b7112a60088c4e894b0044700444380223c5a21bc01118d510ce0088eda8843004463643f780223c0a1ebc0111e810f460088dbc877f00446a743b180223b721acc0111d810d260088b14855f004475a429180223b6212fc0111bd107560088d8e815b004468e409b8baa0e9409e96a5268a0d2ca68405b848a5cf494f400980220d24008805b1cee3aa40048ea31d2210641578c2b09ea04fc056850701ee03f40ea809b213e021465541d5a8d210d484e86750cde45dc8bc871b22e902b691e946922e5026e0088ea9033a30ac74880ad1b0e07545578d131d0a141c04d40ad80223a44754819d1856016c73b84f5015a3a8c21b8419027e0d6491e91710a0e05747428f911102344a056c0111d5217f4004c0111d52175c02d8e7704be3a6c090829100123a141fb90cf227e02cc09693bf015a4d1c08785592862156a056c0111a26016c73b8e9b1d0a0fdc754803d212a021465595b70d7e13ec2ff8b02801300441488ea91d3616c412f819d1856175c02d85b90a0e131c24285971d22174c05680090762227c935891126864d147588d871c5e05fc3dd93090aad0ec674d805b1cee0fbcb6c8d131bc601546c384f50e0a1082056c0111d52141c12f85b905223a44263848f0922165c2eb84c91d36048402d8e77033a30ac1d883ef1a261b9c05684f50ab64d1c8a143b1913e228c44c83b0852300447548e9b0242016c73b85b1033a30ac05480f901f6275c44f88a3113224e414880bf01720ec4286810f0a4e450c22790688763004475485d71ee23ac41bb8b411c5d0dde3dd812285233a6c05489d7114a249c74284a91d21097e12f8e9a815b0044754819d18561aa4056425f8022016c73b8ea90bae0484148837700720ec412f8e90876303e4a2680470962104c808864526d6451c8a1845320d1097e02d8e770522150c12f9727095e22e427a914286ef016c2a180fb1612097e19e826d1a2509662e9825e82ff1edcada40ad9d62215438087af0f3204f4717405b9d36016c1bb8e9100223aa412c819d185605fc09e8e2f015a3ac442a83f329e21ebc6c389ad19222284b6c8de2815b004475482590ac614242dc819d185605fc09e8e2f1012211488387bb07823ab4056855d2a7a14342cd8517085e10b455086251bc6132c26382b1304a4e220bfc0111d5206740bf8c2a86ef0044754819d18563a6c099817f9d2204842d885d302fd016e0088e9b02423aa412c85630a123a1402d8e9109e2450a165c0a70095016e09682cb00223aa412c85630a120674615813d1c5e3a4474284f1155e016c81f903b250a361a165c0111d0a3aa412c85630a120b2c008812d1d0a3aa412c85630a124f149a393070122012424184a50de219041cb909286b300441a4c5fd1d5109660088ea904b20d6474d417f9f8e0d24a22817e86b33a8c17ac13f02425d941a49838859745cc2788e90858704fc26c405b9d0a13c402d86f124950af61ba829e855f00440ce8ea88523004475485b9288e10fca26972704da004475485b91d0a344c02d80b321ad09fe320942884b3067461541eb9016203404b412583c646fa08dc6470fe5033e80986a4816b0d6c8bf40998b6e0e0c40089912fca0d6403388f911f61d2c3ab86c10da223540d488a12502046c09282c311da026405a888710be) (ReplayFast.packedGroup 6 0x1344003854503c6431c092942904fe192c83891b501fa128412141258bbe0f1c3e1817b0c45038e0cd80e2810b066c04280e38a5200142f180c38da23d12042c26d0a52066c00285e30da2060c0714005833600140619813010a07142d985290336200a042c19b000a14a40c180c10956134427c87050186604c40c9281114a232444f88d5036a151409296cf234e021428285e0824b0e5c53e826f0d2608ec1d4952481c7134438c811f0b6656dc53e85450d2625cc09240c3833614a400286bf104100160c1852901860014071819b000e055442e40e38b6e1be47fc870c800b14a40c180c101be1afcc0986cb0d8216dc1c1849704a620040cd8007057e0e5cadb826f0476092407186f907a6537c7d797e511f223ec47681a9114248ec3999281068a00bc3e5875f000a12ac32b8b9e81c729f425540df8b6e0e0c58c40c38956060c06085290a0a0f1c2ef80df072a1afcc0980c3234e5b3c2bb812d03260584071873f04a90e562db8383102e1c644d3811f10f24c6418240df8336001c06f81b38f2e217206fc0df03061be47d7851281bf060c37c80c10a5216dc06f81770aee04cc7d786590e0a0e5206fc1830df2177c1e388090a0a14a40cd800702e2037c07180f5017a092442e8fcb036620f4389866b0cea12043fd8fe723a21c848e643519f6e16a20c1c4ab01ce1f540c183c306a2139c2d383a11f5e15fa1a8c5290b6e0f0c0c187d50d5a169c357811f1ff21c641a886bf0da25cbc35181b530251ab629485b70faa0e84356870d9f5e17120c1c0e702ee14a43ea8183070604cc1e198390afd0f0e2948a1b0fa9060e29485b7000e066c267870d0dea039c0bb89bb03061f5440483c302e209147c8928520a6513c42e8155105a5d1487a91cb239a1354252482d8b6e0e0c275850513162056ba285c68fab14a40cd87d50bc62054415c5810da6208638c88198242198a40ac01d0b66200eb8a86628fab066c29484f901ce05c436888810e32160408f82450b662e4427345298336001c2f285290faa0e040738177026660e431f47d58336001c2f283d709321462294c0070336179436683a30a511c5e65788a9134e0e3cb1b8fdb1d05063e1c787d5031d02c638b80b08f9f0e8c3e747ab8e0654843cc92670f5626b2000c5d50001063e2ea88030b6a1b441c789d9031d0216042868b04311fd634f86350d491b9e37387f490231adc2654805888e42a23fac40527390dfe6508bb919720dfc65d416388a6058a3f9c1ed06411fc63688b4883cf13440f384d68fdb12a438286ce83cf1b3436786bb0706079a20cc007083210da22fc45f185d1f9e23186008fcb0f040f68fd913fd1f161cb87c48fbb0bbc15883448fb30f043ec441f883e31dc4bc8b068fab175495247d3a88e0bbc32588888fa3328c654963700111f3e1d28bae8f87585441e47b7a7be01dcaa3479d8da226fc49f44cda7e250a2253c64f136d124e2498d9b0e0a3bb2249c7030e02364a22fcd8b1d663d6c75c441f98ee107c22784412141107e84b8449244d006600c841f1b110dce1b98b2a883314643638aaf0d99029e12380b7014e124c86643cd822e1c621bfc1210999050e0a1857302910d5e4048a7d2f16129a0aac15509560d5c1bf84a52e2a144a1bfc79708bd0d5e255835706fe3ffc14283cd000e133ca158155000e133c37a87eb0ff210621abc4ab06fe0a1427a83cd000e133ca15897f06ad0dfe25587fb0fda0a1427a83cd000e133ca1586f502aa0dfc20cd1cb09ea10642db897d0c4e5d1431e879d0b850dfea7a80f7239905562558007050a146427a87b7079a066c267942b10ba1f0c306837f1ffe53d40aa812d0ff603d407b88ca8f870a1420c91e70ff6472a3dbc19b000e1a342f283a10a533ebc31f44e782ee0f1c4048171048a4a0cb389291122a139a255c19b08791276369871888bf16dc27c8b1d0b1110f6003885887c70f8c83e4357a0fa479c22591f486ab12ac21e8ea4855f13d427d8e7a850b06740664257a47623ea066c171000e10cc01c80cd03aa0f0c0738257015a091414c81e1033617842db8285076205dc09982af0d424a14ba2825e855f494453288fb2b06097a142c2450072001c21982850d4249447e688fb2b1a097c524923a850b001c21992851f9a097a12bc7b7000e286c21940d384ae252a066c19b000e10cc2db849d0d420ea42f080cd29b202b2066c5e1000e12743508359000e10cc1c783a9079e23e447388d50b6e536c35f88fb116a0abc060870504a60d247fc825f2b6e14a40f1828508be033406983570a4a0d5224ec433093a1f0c3db85b707464c64a6c88fb1dd202b23e1c25f033617841d18fc8893b10cc14887c304be4a5c4d38879093a1eda3e1c7c307461eda3e1c2b108661f0c3db838f216e2aec47d8f43072e02b23e1c32b10b91ede0cd85e08f63073c849479f8d122b120c7c6d1031d1e4e00385a48f231a245ad83d48f1f15ec0db85ac8f1758bca784151876e0e44158815105d11e2632482e88dab159436a86d30a622e0c29e40af8b6e17544a595890e32266c0578119024200023bfd2712b251dd630796748edb45ac89b816521190b1697d82c48ed70dc401382e68ed351f4408451d8b4a1d3c2bd43b9800e049c21b86bf0b6e0ee44908fad0bd50ee61228393018209a40da8007086e))))) (q (q (q (ReplayFast.packedGroup 6 0x473a01dc19b028616dc1c7814b0216001c02785eb0b9216a4252803b13b1052e0018837106a1eec3d4880902a2050c08583b707be0f840ff81cd048a4acca79814b063507361f08007039a51fca8891d30e121dcc282823e839b001c0e683e1203203f427794bd0f1d07fe00396070c825bc48e981972dba00ec2e441978da615ea0a8c33102a20cc40f980070006042c10b885319361f7c3f082370462065c07c80fd0c72038c264874683b31f7c429415183e6000c1db948f0f72123441a80f5053608dc117864706e9050e00381510a7a042c2d580030ef6066c21b953107ae1eec306813f02850546003810b0b56000c106811f02a207fc10b85a528fe51c40ec912b06661caa10bc003076e0e4c12281bf256603c433992c321120b74a1441ff804e07f4188887b03b216941c982450635076610682532ec5054608580070b56047c0018151062207642d281b72d950766001831103fa0e4c122873b1f8a0c6a0a8c00702a216941c981d7848a273a0a8c10b000e16ac08f820d04a60f840a84199a3fe1c7490040f78b76001a027c11f2dba12742bd400387c2000c23681ff03fa20741de810b0336067c003804f0bd606642e4937f048a0e4c39d80f701ea03c425282dd215609a42e38027009213c45bd88ca833316ac40e856d08da00ec0eb85a9220e211c2a884a50b5a472c8ea868909a61dfa027c19f000e066c001846d103a042c027819883af0cd4ac94199823e20740a896db113e22a44d39297129616342bd96e7108e0efa0a8c53d0b4a5d8cc0c404f833e001c0ff81fd02160ef49bf824507261cec07b80f501e20b74855929f04d21afc0138049023e2dec46587190a3213c4363403b8da616aa001c03b001a0f7c001400d877a5322001c19f000e00ec0a8800d03ae000c378870923a500ee14782728007054400686250006075c0cf800702160ef45a6804f053225d40ff803b0ee651fca3581d90a0a184411f88470e1d00ee4ba819f000e042c10b803b01225d7c0e681990d16474211fc72b0ae2157c9264217833e001c07f8505039a406435288472909073629e85652d3e15b2027c151001a18940eb819f000e066c37a810b01ee03d414b83250266085c117804f099204b4203840b2346187c3bb824f0daa3eac0e6404f845e1afcbaf9389049e013c1e6853c842f1dcc31c82372ebe13220ebc19f000e066c37a83bd0216091439d80d9169a4a7c13490891faa1afc485861f2852031c1dc926706a20f5a0a8c10b02a20db415b8129004634e40708a9512ea075c06c90aa83af067c00381d7042e1bc4130823f04b9098637887090ed908fe07c823e84bb1694b8a857e847f047c55242178b56172420185c682a30da40cf800703361bd41de810b06420c8c0f98297051e04cc9c38379169a20240138abd039a292c3a18a4f02a203e480c811f04fd07362f587990b5105463a1830314761694b6285c8821729841c8832b033e001c1308117021627c451489ed02a20a3c0e6874305ca516c13f941d2031054608589f103fa066c1308abf1452067c003832b05620e441de825d13923fcc42996bd0092000c0a8410b84c2045c0cf800703362984085831d042e16942c680eb08ce0efc423851d0afd07360f981fd05620ba4aba81cc821709840cf800703360cac1588391077a58440858277106a0a0c21d938f1d7e4ff4174807705321ae442987e10fbe06c4329823e850720d400387af10a509de158832b033609840cf80072d2246949c7426187220ac413b8f9d0656067c003826084ef0e4419582b105d6443c3b5819f000e066c53083bd13e228a44f681fd2d0e21ec41293650a5a09dc14789c910a509fe075853c847f11fc3aa421785620cac645823f042d09861589772847f0cac1588c8b1452067c003819b072208fc2b086d3146a1c6408b8f9d2cb22ba4429423f856228a41c8823f1f3a045c24e423f86560ac4645819f000e04044298a8d047e1854a5e8574847f04fc11f4255ac6e14ca11fc56b22d1085e514819f000e066c29e8437042e0f5c4238a8d0d9204043068689027e458210bc77b10520ecc7a6885313661ebc4598a0b0c19078e1de8ade81ab179428c8005086e174c1d283d51eae40c447c868d01aa49ac93186cd2fb20634a78860d02660f5c3dd885d192216ac10b863e83670cdc1734193846608e418888ba83070a441d887850d4105ee09085c482db1b4c52f881682ab1b8c4e241258b66198cb8a85e481c74814907844d24290016071819b000a20ac29440e38a52286c294800503061b5c98c88fb01bf2284657857e800b066c003800510b100de1cb803704d902161cb823f039e00de0b68268800b14a404280050d7e037a002c5290306001404280e30b6e049437c83e7072e060c0928973010a1be42948383000a066c00395b704de08eca6d83cf09d21b4447c86a30a622354a1f81e3006e0a0a092c085000a14a40cd80070366038e2db80df0da22052042c005030614a40cd80070bc61b4404280e3024a133ca1486490e32045c08f83570b6504962ef83c7000e05c43498973024a2aa4130864d2852407c3e1817b10ba1dec3d386272b26266c4738155039e0acc9488a670a8a05dcaf9978682ab13441c485b2824b25cc2ef83c7000e04940aa87c302f608c20aac007099904964b986930bc6) (q (ReplayFast.packedGroup 6 0x5b6c5fc4135826a2f320d6c5d3074a07947fb417b835a07a40bd82210162345a110c17b07020884b5280e6844308840bd8381074e4bf49ea4221870205ec2ea8a9703d202c46c541e9870249740d68381050a346461885d52d4a2a5c0738d8d09b64bf45158ec4835b0e9c93f8faf1d79060e7d78ece82f7052c0ce83a71f5e30ca0abc19d0297001c2198383050a180c0d68683030605ec1d89107050a180c1d28007086600e42d7827904be07a4543851f065e053c0ab867729b202b40a580d906c251420f4c603074a23cc0bc418381ce0e840c141c18ba60d620d6d49f0c6505ee1d3818282f30a440bc819f1ce905e60bc8ecd13d230da0bcc19d052105c609f813d192d05ae08f817a829b212c00341359e9207bc51883a511f223ec9358d190ba607a2074cffd070622849e08c3281cf039c71086a1033a30341d28faf1c69039e0cf86a0819b04d41fc40a19c4239d4a458c1c813739d473796371ced00d612e81c1264e026c2418221006a07ac202864f0812192c1b18371061e01d4104821b25da0564177801b0b46201c0628a3b094625a201ac30f264e070404d848102d609842a78553090601d4110820904364bc401a80a1019a4e7c97781590036067c073834101d203fc149828d169e0e6442a40e9a7c603143e38fd281cf067c00d821b067603a407f93e3018a1f1c50c80e725ce4044957937c81d3212c14980f1051a0de41ce826d111a192c375937d0d664042066c19d01430c3c99381c1013612040b582610a9e154c241807504424bc4050840727c603340a681ad01d205e2066c30f02d601d410492f125de03342bb416b82e24e7c7bd40e7892a1adc16340a1a64e070404d848104420c3c03a92f1014203fc073806f019b0a3406640a1800e098499381c1013612042a7855304420c3c03a92f1130e05ac0d680a1296105ae187807525de056400d80c5048a03360d083dd2f4e0de204dc1c1264e0a0c9d8809b019a067404dc30f00ea00d413081e10266026c3bd827f181a05ac71c427f860223ac47488b311fa09fc1d596ad031a174c763427f87c2494460e4221838200d41309327061e01d40f096a30cfa19ec093809b07c2067435083b1075a17840c1cfaf0d05026e09981590226155c2e085d70c060ec4350871b268a22bc474830105f6060c153825f0672026c2f041c184c20c3c03a82211962513c0e08b850b2616542eb85dd2c124bbc976827f0342001c3078221076e0e4419c953b06f25194bbb978a84ff0f8419f41c1861e01d401a811302b2066c0ce843c806b098418780750bb607040bf85f5006907062ed807512e60df40898158806b098413f85db061e01d40bf82090676070401a4283a762049a0e0c19d0ead00d613f830f00ea09842ed817f0412086c10683c505060afc4049327273e4bb40ac801b02e6044ca9d829b21d20a349958b4f0aaa0e640d0812701e217dc2d095e50de2223435984970d5218b48f691df006a44548d64035806a070214dc809078a54ec0b9801b0342176c40480ff018a4f8c2dc84830b424ec425993ef106a5792141c5db061e0eec19b90c102fe513a13fc3e1061e0d047c68845000909de1e2950084c30c3c0ae825d833a00120a1c3932de243843208142847f4d0c28841a785620ed40d3421789521b3ca508420842b13a4366417787220bf2061c5b701921eaa05ec5b5126e22849e081210a1e0d3c24d88de80ab01cc447401d8d121a2c61b8eb701623b7a006c217033e015440483c52a7634e41228299097600741cb80a7017a01d40bb8215001a3bac61e824f1cf5003610b819f00aa20241e2953b1a72091414c84bb003a0e5c05380bd00ea05dc00692e700b602a42da80c3001207ecbf240c380aa20241e2953b1a7212ec00e839725ce030c02d421580aa20241e2953b1a7212ec00e839725ce016c05482150b6e1e7400e8217033e091440483c509760e5c02a953b1a72029c05e800d25ce016c054823f042a093c71185d3117a5dfc44f424f872e243a10ac23f0ba6085c0cf805510120f14a9d8d39048a0a6425d801d072e029c05e807502ee003400481fb0702085485f8e42842b12ec10b819f00120f1402a88092a7634e400e839725ce016c05485b50f2a229449384bb078a091402a88092a7634e400e839725ce016c05484f1042a1afc13581d1164e03ec7e7423f842e067c02a8809078a54ec69c8245053212ec00e8397014e02f403a8177001a4b9c02d80a9047e002462381fb138d08fe10b819f00aa20241e2953b1a72091414c84bb003a0e5c05380bd00ea05dc00692e700b602a42db823f183e11a4bf2423f803a0e5c25d83c500aa2024a9d8d3925ce016c054823e842f015440483c52a7634e41228299097600741cb80a7017a01d40bb800d25ce016c05481e1042e1b145618518842f085c21b85f3047f16dc3ce42178ba6085c3518ac30d19085e1d5813d268a22b445788a111d222f417d86c7069616d40c040bd8e7602f20ffc38f1f1d0736a23823282c72b9431f4151875623b411d96fc8297036447a4143a7c21ff2093d78f02c6201484f410b833e000a027d8211e9900ee14c82a90539000e0a5803b0286042c00185a9023e1c6435f86d1024e0fda001c04f135a066c001877b1e9a4a8c254404f80760e4c95581428077000c01d83330fc2) (ReplayFast.packedGroup 6 0x193c38a933308560882007c0070be2005c07a80f901ee0e6c403800f007a023c044809303ca000c0f48373252209a4083822701c500f600780070be2005c07c819f029a03dc1cd8807007a00fc03f8345014a26dc13790ad048e09241ec804b043102960a68007033e005c01e803f00fe0d142f8819d01ee0e6c40386df0dca206c1ec8ba92c120294b7482eb056a2e1c0b7821980061a94071416fa23254fa052c0f904d209fc0458ab8807f005c07c8007033e05341cd8091007e010413687372b1e09fa03fc017007a2d9400385f101ea03e40cf814d01ee201c052836d06ce091c124837315723fcc025851500da01ac20786a50aba0c7c3de807f068e2e1c12f907e814b0d841cd826f04d2422440d96e9140a0c1c524830b0ab6157403681e4807b001c2f880f906c203dc1cd8807007a04ac087801b0149003e0038841033a067c0a6800f05060b0c09083811e5a4974785400f829a001c0cf819d002e2104157807d001e05bc3d281211d2a5924611416f822e05bc34483d50f2223fc8e7874311920d1c1a28219036a1f120b7c37f02de26d443c812107e2331a0b7d6bb0242331a007c14d000e067c0ce801701ea01f40b788951132227493188fd132a0f5414882570d121f5c1aa8783001e30b416a9764855f001c00b819f0126000c03e91ed055e13ec27a8b591dc50a0e00b8007033a067c03e814d05060b0e7508c291d5e0b0c747428387020b1c141966b13210b1e628925d18e10a467458ea529e23092142cab522d104363fa8102802f043414882e501ee005c0818753029a19bc34e8229aa8e01dc0e9d3bf2ee1043614880f7002e040c3a98007029a0b94337869d050a1a7c0ce884109ba0e6c40385d7085e074c08682c707b2188436f8229136e0fa4a2142c78e7603640ac80ff058e34e455c83c925221662086c291000e03dc00b81030ea60534172866f0d3a10bc34f819d09ba0e6c096810d01b204ac16380fe821b001c2eb80f7100e0f64086862104920b9a0e9c291000e03dc2eb801702061d4c0a682e50cde1a74217869f09ba201c0e983d916ca0adc3108249025a0b9e11494b483a70a4400380f7002e040c0a687530d3e06741cd80d903a603fc16390bb103618aa172c01705220b7623d82d187c6000a154d08f22da059489c429b9082001a00ac01b002a03b200bc291239e053407b80070736005c94d884f104e1b940ce829b01fe0aa41a38415058f071c4c28082855303dc1cd88270dca4a6c444929b01ee0e6c4138007109e222c1a282b10fa50a6e00b80f707364a6c5d54017802e0a462fe8006802f03dc1cd801701822eaa142c19f000d08a61cd822905021b7cae340178736005c1348a39288d005e00380ff033a091412380ed00e6034440d826d0452005a081c1030906000a141c13f1df23a840588f3884ff000c35285fd01c5098627d80028443474411091cc84bf0d841cd8807103609b405a84550ca24cd43b28b7484af32a45d98cad05a2328a127d083041e4702110c71f23a907a699f84a7082107962cb851721de008a0eacd11109e35420e0c005034106b62a894050531060e0c18792832b1a4422185d3162619520c1c51926da1b320bdd6dd0d9905e61a1814b825a1bcc395816b227504d6b6e84a4824f260413640e78b4e100c35140d18902049c00140cb88fa107c00140ad8baa1c0ca90861d1362236453540a187b60f7c1bc409bad16163200ec2572631000e00e80030bc2028473c8845003a000c04d8003003a178405088411cf1028600e80030bc202840ce8c1c814302b40508178815b000c00e8e6f0baa02b407380cb162639da065c003003a212c2f040a1830a007400180ad0f960282056c01d000602b404d8003003a03440658e6a81a3000c00e8285183a0ecc73694c107e626b46bc88a109b634141f78e6e819739b4001801d050a30741d98aaf128a22046bc80c7001e3412056c003003a1784056884b1ced02b614285b7071e000c00e8c1d159239b4a7892690e0226b406880cb0f3203cc36985248007067c14286030006039c05688ad03824d12056c007086604d40bc96dd04be228493788bd1296564c05480ad0d7e56dc2af86a50d5504d614286030006039c0038433108e0ec42ea8b130d05000e1a482850c06001c219800303aa030c1d8884702f25b7412f839106560ac47a188ad26860d62074cff32a79007600e814b108203a200ec285003a05ec09a8f63134e21e498c8f4917c504d609a8285003a117a0bdc01d050a06540c141358702052c283828502f60e8c1e988fb24de06b455d9593026a1afc39a41ad850a30e43028ec482f70a1400e8be31b22296c6c681579e9202661d28abb11f223ec93581ac803b007404c81ef029603a404c83a51082060a074c17b01320e947d78ed0813305ec04c8771029502660a5815701d2210461c401d82ae05ec1e580991a4230ec12283a500720794770839b09b63aec0f482211bda271c0548361252232d4352801d0e9a4742110c3a502f6079477084db15b63aea0f4c84b029507961d2817b049e3f246f640998296210404c88fb03ca055c4c880e883cb026447d838102ae55cc61c40999142026468f800d1bd65b64767409982ae04d400681e503d20e9404c41e982ae49bcac986bf026a00347b1814b1bce141c39a41e59142))) (q (ReplayFast.packedGroup 6 0x18c48c58a031f4a438c4848053092e127c9d4800701fe46444b79185032615ac54085bf0a81064e001832f231e1f2c3f495e30cb6465a077c00300524624231832f041a41c49d1896302160702014c01f065e105c0658257003e0cbc20b80cb0006024c00f832f082e032c29791872316463c01490e300be2c3407c90bc8053000c297832f231e197407790bd122e2c34483806526a245ec17190c309a6464a00fd1850ff6000c237906d08b2462402c832f231e19742b5852f05ce246448e8947118e221400f82cd005208cc14b90e903260bcc187832d232e453417c9195000e1bca014d06d00b2000c19790c322f641c4299852326e60bcc1a180070a7a1d3c8ca82df222200a404342cda31603fc39087c72321007e1979117231d000e197918f003e41b416691890662007c197918f20da0a348c58003230e0b348c48a031f4a0c9c25684b50a8250ea193c32f231e007c8368003230e219419442f98f9a4f0a00fc0fd230a0cbc8c7918b05a60b1c8c39189275a01045ab832700da465404a917b232e1f34397820d0fce0cbc8c7865f0a5e15248a6801f05f21e6a198d84f22990bf649782fc865f17f43fb800710ba0f848c2432982ca444218ed63700390c6e04c8ee2862f0e9418b96dd17f50c5e93a800d0a150c5618a88fb114258a46924315932209745e7427da2ae459413e90de855b45a4905853724390a8e1c089ca8517031c0c488db051506ae29185392916152a00ec667062e06ac1518c5b003a2ffc333819f18462b044208c5c85472114333401d8cce0c5c1568c5d003a0a8c62f8a1b17a60714006958d15062fa2156c667033e308c0d588410ccd007633382ad108200745e98c5d0636286c61142ad8cce0c5c0d5c2a318bd0076333800f003a2fa4006819f18be0ab4611401d8cce003c62e838f100216dc1cb8bbb057e279418d8c23062a0e8c62f90b729be3f9c47c88fb11fe1afc36886cb0d82235445088c9187e0304c09801d250209bc42281b5068a046411d8c5b03560bcc476874510cd0c6e0cf8666862f067c61142a3862a0a8c5e94315801e0ab662e838324ba312a155d0bb02a9096e1a682ab055a096a0b7c9a710f2266c9358275263205ba183cb890db60efc3d5858c8607181c210976b07a10c060078854816b0d9cb7b80b4810f10fc04342fd887e1402178c43f07fd0b9e21f842885cb10fc21342e3887e108a170c43f0849000e228800285b713d400142d5889e000a169c44d00050b3622580028593112400142c7888e000a157c44500050a4e2208002851b114c00142838d0e000a13fc3872d9909961cb8fea835b4c140d641a78656069a131c3c10fe5097e2ed837681ef03dcb5a41d9906a07620d9c3910365095e07e84ee823719c408d423d8c420fea113c0f70c2d086e322842a82ff176c0bf421981ee5f420c8c3af0321082e1de832883d307ac5ba41df83d62c8a0cccd3d1e4a3a5493f8f0683031e2cb6d416f8e5a17a20a7d26b25fe4d142d3412b871e20044ce894a820b211406cc8470381005604180150255031608f813d029215ccc1340a584e629ec190835d216502760038437013a158419b88f50ec202a456185f2813b001c21b809d0d122b14333409d908e179a04dc58d086e252c4d088e5134a21dc04d85eb0722268c469810b06560ac43678a57036a2a740bb409b886e16dc2c6838d0bce0afc3a882c9023e060416682e10ac202a40da85ef06622adc04d408f8cda3e62026c5b904da6104265403f809a194c20a8027009a3dec9d88457011e19f454f80ff013a4b7403c8a9101821894261863900fe43ac296803f0a2e4b8a01fc67d00f24f8c01f856725c5028e85d87b50e7254f42488ff2813b194c02693b108ae023c04e84150cfa2a7c26180fe813b4ec404784570cfa2a7c07f80a3004e194c0268a911ef64ec4178821b013a0a5414784590cfa2a7c14282d303be098c45f81288147009c0268a911ef64ec417881f3013a3dfc05180a527c6153c5c940a5a762023c22b867d153e03fa051c04d15223dec9d882f1011e07cc04e8295051e115c33e8a9f00f2009c12e80ff25de05641bc801b04c6031204ec45700fd023e02693b108ae2a440478297013a01fe9c1807f0331027633e9405288e023c1468293004e01347bd86530cfa038c69c809d03be0994842409d85660b4ca93408fa88e0bc410d8027009a3dec9d8867d0ca64b74047809d014612bc052854d01b217744cf85a10ece077a06cc08f002a0bc402693b108b2086c33e8a9f02560a12052c67d2809028e0138653009a3dec9d89447011e027422b84590cfa501496e867d01e20584a7284cb0ab6123c876409da5ba116433e80790b7212fc2de94051fba1eec3da83170f5e025c04e86b90142215a04ec6bd000a03b2047d2dd0cfa023c0a79404811f01347bd92dd011e0c541058133288e009c9d8845708b20bc410d867d00f22a443298023013a028c5bd837b262e029431c852d05c61ffc08280d928365014071c54f0aa6223206cc0c70b7212fc2bd84c50ba21b2416d823d074620042f388b10311029604e8aa90726506c2dc82db0341023e149831925b901fe9c1871f0e42480a01fc67d00f218a201ec08f0112008a007c0070bfe003a00bc0d922a9003e00385fd000e210400b800f0dd2137426d929b3026) (q (ReplayFast.packedGroup 6 0x1d8c1be81ab032e523c014831f064a405c39e940b14ea04d455783590b8d0116067810b000e017c1f0837d035608bc0cb825d0c72204c17e80450426405c14285f9010613ca109c25d000e1d8c0998825220e04d4baf821304b24db42be8586832f001c42940cf800e214c002810907c20df40d5822f038a033c0cb42e18d8e220428c4197800e1a3412e8437023b1e4c1c58162819f0f841be81ab045e071412e811d2c6e033c00e411d832e1c640908654819f0e441f0837d035608bc0e28029019e1b4c36586c10b4e4bfc1d5838f10024d149e888ad115e047408c926f1e8623a493c82a5096e1d1444982fb16d61b5a067d63707c20df40d5822f038a001cac99589133602a493582f10de21dd40678577018e0b8433242f18e32045cac480a90b6e0e441f0868104ba1db40ae85db05e20dfc3a1876886ff1db412e82eb00de03fc239921683570974003853d0ac2148cb6e856d072204040d5800506fe293432186412d421b541e6437f8a46152c12e9357011e5a342ba815d16590df61f0825d000e083482383db10a6191cb03808f0bb60ddc393815d22b10dde12e8101064a2094b7643758ff2411a10ac00704290dce003967686e301ac95e436ba4224a9c1d786ba86d3188cb749786866309742b0854b0a720cc42b6436384ba1c9c18196ad0bde59f4317423f84ba08fc2f74087866e291c35f808686bb4d0c010404980921622094c3cb0381012612e858d2952169a021c8bf02520124021873686b31b1cb6e86c285fb08bc11b804910250b9617e82e486af143c53c43558a2e1482155d3b505550d461a584fd0d390d3690a82c724150d2e35280290d4d0c9e1938f588693055410c418f8766063a198c5d5254d021e19b8086862f132c0b084c92a7a123c1b5852085e324b401486a485c30eac7f8415182a2227a059c58d016617ca0cdc5690d760c141e8819b2c9e1b3a157c249036209ca0b4c5ef146617aa098d57d03d102f607f80cb0f8e01fa019c5b10242143c2e6813f07661bbcc0781311f4622b4457878d114224dc44c894113ae149c0b4853b017a18ec01982af05e221ac3ae42578e5615ac12b42d18ac2152c5728532828700340a142138d4a00a48ce41ff8b72506a0cec4c1042500a60ff8029033a47320ffc0fd03fd09860cb86c883ff1a6413093b10c8a07fc168426180521a6434b860f202507fe2fd86990d2e15c20b2d22d214a0abc91e40298c8a08b434c8029033a47b48ee907b03fe4e848ae816528124482014c0290d2e190c8fd85ff000e217419b872a805317ec34b802883ff41ec15791e48053001c014419d8d3213ac32386450c820b840ce84c9302602a40ff958905b61b4c2c441ff8c820674275864509921a641a5419d85c21a64130869703fe1b0c18b86d31a56447c054819d0b6e0e3c62283311d06565cbdd43318d2e07fc34c8261033e1b0a18bc6970d3207fc3208261062e1b0a0ffc2e1101e1a5c1a4885d06920b8434c81ff05b60984407825d03dd0c5e2fe91f683ff07fc1708f45223d07fe1a482e1101e1a6413086470da60c540ce8331062e07fa18ac3151a0d0d26170869904c2191c3208643033e0d24385839304d65b742e3833727f50d2638c8117023e171c19b82ec85c31a6416d82e1000e1462170c69905b6098427586450c820b841a88eea85c313ac32286410d32183c42092af069250b42fe82e086930d24116834d0e3a474a1a4c3490e3a478c16a908286a30d2c264434da3c60a4c8f5434b8bfa03e4170434986920a4c1649098869348a416a90a28687309409e8e28866b174cac988ab26890cc683b800883df3bac6918c3d03de39ea197c78b07dd0ca63ee8346864f40ec146904a85f354e47ec42f3a4c64a8c61042e38e860862170d1df23da0b5483e42df8a320fcc1eb42cd872e27da15fd6370cb10a5e1f0832284f3498c0e44005800a001c0de838f04f2042400e8121278253dc38c889f0bce1afc36886d324c604142f9858d018246a410b4279827a09e4090866484f304f40028007037a09e435796dd0a221a440c081050d0909e638c86d30b4e1afc36886a301824a0444f926b235208fe11f86ba837b10dc09e868c810f3d1447a402b9f72293413381c5041a001412982bf000e10dc34686cd027a00ac42387c107ad00ae34e914f20d600ac0de8086824b571495b4109800e0424092816b87c2052a084c00702d609e408485ab0d5e32bc44f800524d617acae881050e5104260b5800704f25c5434683872782227c454810524c6269c1eb96d3021109e631f86650b8a16dc38c82a704fe1afc36886d3036a19a4c09857e824b049413c863f0cca17141d08fc884f309e436c86ae84f309e43ad868c826b110c09a851884af1bcc0b5812d229506de1ad93ea832704fc97c417b836e000a089c1132c11049e09384c882e305c45de40efa2064404163910480bf13140bd830480ab19bca034053801e4272016c83509bd007e02f84d505fa0b82001d18d0006007c8c28509000e1fec014c3e110b9007e2fe9185005a007c8c3832f231e462c014896d25a2245c07890bc805300b40149189065e463c8c58053232e151c02a911480a70cbc8c7801f230e18c407781932316000c32d95e30f9a1c848ca92df232100b6077801f230e000c014918908c641b4016832f231e) (ReplayFast.packedGroup 6 0x5b438c81b50bde045c08f81770bd50116021838b26da01142db80c900410116003809b07ae020c1da8333027e02b43d7860c80871b5c2c4825d0b1a001c2d2934301be22b2015c3af02562e2415281b5036500a60148043021100a60e08043008a016c10f8225044619c412e8391024a00a413392f100a200ac47a808701522d2a014c029022e010c12e806f0e324a04369889f029e1632083c11d0d1901be3c9838b0086001c346825d02c610da014c04500b6087c12e804304460e4409282250052001c0d982ed019e262202fc0070d92098438c4043800e010c0e0805b008a087c0bb81170562088c1c882e90e8603ac0f9806f000e016c02281f30086070410f8177022e0ac4111839105d21d0c07586cd04ba10dc1d796190ce250d41da81f9005207ac0f0873b0a5a07a411d87b3281e2afc09993c5220e2e9437a828b0aed010e0e08043000e011402d82230295010e02d83b5008a07cc338802903d60894111825d000e1fdc3ef884700be10dc2d583d701061b341c380ad02662ad42d284e506460db4021405f84ba017c2f597150039017e02d88470fd601140f9805f07a20406182818109ad017e02d8045043e017cac689ad115a035ea90835c80bf097437e804500b6088c18381a501860efc2d4812b0582475a02dc0450ce2070402f805b0216081ca6680d7025e19c4a669815019d035e3ef8a2880b7017c022867112c6082403a87f70fbe157402d40cf8fee1fe4142405f83820114003885300be520c0a180cf008a19c402f820900ea258c0e0800710a61a7c32290dd00fa09741f091d30e1214147ef91330e4e4be2067c0450ce2017c98694830382001c98f811b29220db41af83e105d205e202fc00710a60114338869f0236070412e810b0202533402f800301ae4fc4883819302f5017e02286710382042ca66800710a60eec86e811b072609ac1b6805f03b20a5a02fc1c10202011400386710216081c097805f299a60541f081350e0a0aa203ec6a500521a72022c25d03420f840b4804501ea06fc0de81ab01f2060c03e826d108e1fac8a28265019e066c002827c80fb05a402280f5037e0e4c0de81ab00fa041c0e4836d108e1fac04d82eb022e00140b341c982d2011407c8439020e009c07a81bf037a06ac1b0825d108e1fdc3ef80a101360acc91d9609135a22b4008855d06c506f60d5804501f205a40e08393076a0ccc3ef82732636041c13441ab82d2011407c911f01fa060c00386a526ae1a7c23886190cda06ac0cb91070fb216142c8875907be0f842638377174906ae0b4804501f2447c0c1869f0cda4d5c3528477000e09fc0e4418384ba06f40d581bd008a08ac116802902d201f410981c1072603e40eb809b000a23d40c1421384ba0abc0d0839313f906f6003885300520114049869d0cd618641a5822d04ba09642b781c9045e06f413141c984ba1c9c0ae915e82d301140b481c9046a00a411680930d3a0d2c335866f000e084c13fc85304b327243ac421384ba05742b78212846b072402281691eee097400386a5011608d40ae92ef25da1d6442983bb0bb6581c321810907220bba12bc0f90af908d602281690d4a11dc238846508ea0dcc0e48007046a1c240029162846b09748898fdf0ab21c9c8af41c9808a05a47bb81c9045e1a942328477038209740038a0f0006035c11a817b21f2157211ac13f22bd05ee2ba863d02f6170a117c029045a024c1a841c9808a05a412e800710a61d641e0822f005208b4049919d069627240e4422f82d21d6400380450d4a040423b96e50e5647ea109d0650a6a1b820e4c321037b0adc0ad41ab908e06820b4c1c10fbe1fe43f588471f8a3f040228f7700fa05a40858273064a14b4099808303070a240de4169808a033c0029158819f097403492ed05da0422052c00700df09740c1843680b709740ae87270ff24562022c1c1000e01141ed80a50216001402d806f108e0f5a037c04507b60294085800500b6033c12e88470d0a0f843fb87eb07be05442d48921077e1b4c38c811712460bac142806f053105461c78801054e0544b6d40cf84ba211c210405b8216097400380cf0bde05a42c68393256606fc1dc80f100b505a612e8007086e034c25440cf9052001c1d995f12d5a136445688b324de26cc28c894b046902960228169108e0ccc3ef83250266020c06789f1037a0f6c190811f0e321afc0d580a528d506ae11781b5054a06aa0dec25d0bd616a43e08304810709740038083086d06ae08f85b704fd05a6022884704ba026c1f08169019e06d418381aa819f08bc82380ce82d3026c00281bd02d206d41179047066106f604d825d247622b40de86cf2d5a0f420dec09b247622b44d6825d0dfa07249a196ad004105a62db825d000a05a40de85d50f820dac18241bd8d0a28cc2d440cf84ba15842bc80cf0ad106ae36783d10d761b5cae888ab1295033e0618538813709740038437037a020e1eb87c10d9901161ed80cf07c20df40d580450f0e04cc003822f04ba071404d8197225a042c1f68083022e060c9e88719075e1b4c36b4183800e060a0e3c6bf0d6a00948394083819e0f8402289f1000e0ac41c89772808b033c1f0837d035608bc0cb810b008a0e4c0e380830426441c7f9866b016e4022109c00704ad020e1f08045019e042c003805f04ba)))) (q (q (ReplayFast.packedGroup 6 0x1205bc27b000902ce0ea8004815f1b9c00240ada5b60012053c5d7000902962b1800481431764002409d8a06001204dc5f10009021e2dc8004810717fc002405380a625aa037c3470441018613b800480bf00142ec9107282e1f6202dc0f9000a19dc2dc87791022025a028c0051fe60d52022c0050a0e16e438880970d6e06742654043853a0304973857702be0ef4104403d833e0012015c4d30cc20b92014c0050b7219ac9e685ed0e25008600285b90cd60b1200bc6f70009004614c8aab053d002e37686410c921ffa003c5fd000b00440e0800500560974003800b086e17ac1dc96c30e91002e0e0801102160edc00580050056001c00b85ab07ae1a34af882a703c25cc200bc1c10022042c1db800b000a00ac1a985a902a21a12008c00b000a097400380110d9e0f4408086cc8023004412e8007086e002c16f40118016097437e8011000a09742f5800b2db609e444f40118016001401582530022002cb6d889f24d6498c06b40118b961eac2d4400b800e036442e800501b2001c0b540058382002c0028043005600a4003801106560ac41da940f141e214c3f087db0f461eb47c381312bda4e8c1b080fb01a100461f080050041002e0028043005604cc04183e1247626b4456801700420044005802b072e001c1588ff3059a5af43d8401784ba092cb568302800b0014099801707760974015809d0022010c0148007007a544c02283e100a25e1c2b4853d0a620ebc91d86d1115a562420d818880a309740ae85db10120044005802b072e001c07c960902260d8408895810481011612e8005007a005c02195130056027407e83e10022010c01497870ad214c455784f6807b00140998017108e0eec12e802b013a0044021839700520cac1588045220e2094028807f01f60d8401e958103a207b43ec8abf0b822ca420c87430b6e3d0c456818d075e15a426282150d121da2028c2b1002200ac1cb80070d7e071c01286eb00c21e22022c839106a289a002c0170776010c014804501f603c407c80050656503c5078835274602f2022c3e100560d8400b83bb007a073c022806105620012022c02b007a07441dd839704de092410e8004807b00440158397000e09b439b87892125005e4238011005600a40038ae7066e03e484884bd2b6d0046005804300560e5c0148007018200440e295b703822b9c19b803d212257143b089051452026cb2688472eed00460e0802b01820d840058043072e0974003801106de005c022832b05620ed43838853014256041cf910700a200ac060802904ba14140af807f271e1072028c56f239d011600b825d0056065c04e804500a2001c34481950d91014601486aa808b0974003853d071e0b4200bc011026600ac06083610672005c0828021808600ac12e809b247626b4456821705ee08fa00bc339008600ac1cb825d108e0ac41da957d2b02020c0d8923b135a22b446b821707d6410c1e8819100410046015801706da0d9c1248045067255f44238a1300210116015801704920d9c0218007000a069c507832b281e214c10087b303da3f440e89812802f00ac0608361072e09a4013852d000b001497c401180861c540088197067200148b6400b808600ac1cb825d0016004c00d8175048e005c01380510a5a05640228715002200148b2404580a2004c00d802b072e002c00b802702ea091c2968043016e4a4410180450052001c1dd8a4901ea211cbc3852304aa14f2028c02b048e0e5c05b826f0d7e05d4021825d000e035421e907303ce05bcac9404981ea5e1a022c02b000e02ec05340438056003400381c11242214a015c02b0382042c003805b020e0144b1b851303820144015810b008a564c4cd926b0086268c4bd8719022e562405496dd00b601240028029000e174c9a2818b0a961abc06383370aee0a0c16d87230dea1384a48829d049a248c9d89697248d016e028825d000e0c7421b4049808a097402d9589009202ca02dc00705c21e4a024c02b0382042c00280452b26039c4cd89a5075649ac43b818d00923e142e986c480a300ac0e0810b00a2011412e80070d92179c22183350d21014601581c10216211c02d825d00a2163202dc005008a001c821871b031a22b4459926f1366564c28c94f107ad014612e8007086e17bc25480d308410116003802b02520974022843700121e4c28c810b0716174c3469345115a22849e0863e808b1b4c12e858d25fe00ac09485810216169c589857e8057011401584c5000e0afc36640438052017a015c051008a00a4003802b0086017c36440438056010c022825d0da6252c4d1897b00b6179c34487ed0e49016e021894b133623540158b89037206ec0d286d30716014401483af0256542438c86fb0dfe045c12d805b00bf1a24355405b836a0144022878f02ee1a42015c25d00a20114021800700b61b242f3805f0a46045c08f802b0b59016e0218051008a00a412e8007014a2e240da805b00de15840498239066e1d8a037c6d30e32045c4a5899b11aa2cf400384f7005604d202dc0431296268c4bd86d300a201140148007050647d48ff877f0e4a15bc429877505b61bd4883813509ee0cdcb2640518eb20116022810508790116021825d000e011436786cd108e0f441c686d3015d01164238043071609740038045086e108436985b71712) (q (ReplayFast.packedGroup 6 0x12c045810904e2007c053851700a2558400b87a12551007e03684050106016c106806d01c2012c12e801f02ba0ef4013846f004242d2013c0272d9e54ec7bc401f81ea097401e806d08de002c0808535080a09c4106802104ea020c24b810b077a0a5408996cf1ef2030400791a900921afc32b811d022a018c173801f123a231c08d411d80aa457208dcfb503e243ca08ac05522b5042e036846f001614d41068083080a008424b810b053209147bc81138006090c87b801f23d208448db410b8106016a080c06d080a09c404180870ce6025c97d848f233d03b6106834706d102b6b248e9c80f30e3c1c0800880db00c400580830042001c23c40218106086c036802101ea0a745178671077a0af2036c641302d008613880208037023c2ae400b8062002c202820d00f203b400d80ad012e123c106806d08b202740438405080e04042a893a301c202ba080c20d00da41ba056c0310cfa002c106806d00f203b400d907080170834018807901da006c005867d020100ee08287d90689002e01880790afa0834076801b013a05547e8800b007602b423180a5280a03fa056c0ad0922165c04e820d0206418431183e110aa044c1a2403b815a12442cb809d041a15444b193a3014a040c085803b0227024412f410ba20e042c42a400b815a123c2be809d041a001c830810112c6281c3d7800a8203001c85a40ed8cde116c056857d091e283486e4079800e00c400d807901f202740438103130e101425880b9015e15448384079807a00c4230845b0cde10e4060801b013a021c10680ed012e17b435a86b10d3e040403c93a311822c3a080c43906e903b6230845b08720274106869501da1edc0e9954681db027423086950c86190422d80b71fbe03b421c820d208e124421780bf068a03de011825f16ca21540ed812c81db1244106855100f2258c50380bf0046097c5b282b710aa03dc09640af814e5a8c21781eb19b1006e10680af1ef2030410680af1ef200c4202809d009210b4218801a8093021c04b8fd13045006e10680af0062044c024840708b201b497183fd041a3de45af96cf004e03b400d851b01360362076c09d04ba03fc076928502ba5dc2057c20d0062044c024809d015e183c216846b02021afcad08a35015a165c24880070206519402596e904ba0acc08a82cf06160572080c09d020102be1068031013a02bc08980970c9a04062be8007020102be04380ae82270274043866f08b6191c04b80af891e17b4ad080ba809300c404e820d000e044c0608049015e0c3422e91a70e220882089cf7902a6040a024c031013a08340608127015e3f44388867d00920a72036c06d285d04260b981a2820303e408140fd80065bac83a40fbaae623e493181850baa5a94b4a96bb092607bc97e8e3a80cb5dc401a91ce80c70194031915681df184cb5340e79d26592461040e3968e3eba069c6410c8a095a04ace8f1842522c712407d8ae61822039ce931a2a2204743406b81f203d416540698206034406b803501c60732033c0a50aa101761ab801c80ab01541a18ae31f5e019c79140558f7e04fc8168faf0039011e287812113ae16c47c4403b810e19d41624039801e0022018c0070023020c02a801101f5006601e8385003227344ef4011808e004402a804129c200e403e4011808e0154020803b012a01a4041804701f2083401c80110c02015402080f501de125c073805d067a104c316803101fa434a034c055008e0104a70403b808e01ac07a825d002201cc082814d0e2a01a485c83bd007501a6023806b00d203d40f180d3008e0044300853481a700f400880d3189a309424c8c6681a7011c034803d0022457c1a1813d1c922ac40ab8e5c81130e044864073808e01ac034808901f203d401e825d0022180401c808322a601cc38a885503c6003c1a28f67055a45a4311817080e700448a9804700d601a4044803d0c0200e4041883b00e603261a38fd9068901ce1a6920e8073015410d80468023011c02a821b00aa011c0208083002229b407c80730a86104ca7082310c1e05849d3803880e7011c02a8a6d01f20104043808308265384309860f02c20324265942d23e2005c05e8ff326f201fa01cd42d0179004602a8047008201ac04a807303ee06bc0538a6d010e038407a80230072145c808888d091e50b400b84130c2601f41478295106a004203ec08300fd01ce02a8047010629b407c80a70082104ca70860f02c250b452e404780aa020c03980ff01a6011c01e80fb0962150c4818413279e183c0688327261204049d88435277e01dc01c854d050a01f4082834705f20d1203ec08300e6015407f8047279e104c9f292af00fd01ce83e807d051a0424039930b23e9042604191e7059247b2073c54300a9034e043944c80ab01f408480550872034a03ec08323d9015603e808302060154073407d8106040c073866f00fa033c0418103284e039a069c08301a504268fa82d323bd041e0048caf194504069d8942d046503f686882c721a903ee994840d14da103c307840101a1039e0b280e7212a0a4c84f40e782ca0b2416a9224805b029c2cb953d0d6e00b42ac40dfa37e083c84040d9810e05d494e40d7846e00fc11c40d5814e5e5a069d1e723da0a4c8ef4005862e0012064c1ff000902f62908004809b013400240bba5a6) (ReplayFast.packedGroup 6 0x9741fa801f0106008414d8b9907020074ab9803b11f6228447c83a5080e0414043803d10025b6c55d88bd035202a404c941b02c234c46fe825f168500ee12e801d16aa3c8c04c8f06806b00c40058407010e020c060804d283603a2010c25d004200a65cc801c804300c4005825d07ea007c0108381080a0e947d78023006a07740148e58806b0e947d785d31e1d00a6018800b080a09741fa801f0042008c1d28faf070255cc47d81f5014e020c48681331e1e02647978807005202f42ad867908b610bc3da804500fd00a6018800b080e020c0b0810f01f25dc2011c3812ae623e4931926b074a3ebc05385d5152e3ef4b528f712b2a53c437a8515018e36740138e4680430e0401e825d0106038c62b8f250baa2a5cb5281991b52394c0609725024d007e1c0949f00b9002e01880830afa03e416e8229007a021c04185ed006215f407c8635003e089c00592c110aa040c14080bf015202dc2cf91a72226028c06a823d02661d0c010803d04ba048400e802300125b24685402380fa0222010c03d04ba03ac00481fb0545002e04380830bda00c42be80f90c6a007c113810305ba02fc07880a9016e12447ef803d04ba00842178b53214e002c34f87d101ee258c0118345022e5eb40db87cf0545008e01e869f068a5a82010c083006215f407c822905b9007e04180310afa03e408182dd017e469c24b803d025a204c00f80210046551c03b80cf068e0a12011c031085e2d943124021825a020c16e803d067e258c8239217240a231431b913120ce015c88d401f810600c42be80f9020602fc05b859f2226021c2f6803d05024b0400f80a30682473a00fc083006204b416e954700ee5dc200dc61b0006014a00cc7a50e31005e38a92b1077a037200ac083000e47b2008c0070022024c34d80830206035c06840139c5a3a646148b310011002e106800301de186c309800b0026005401f84071ef25b3c00b8207003e051a00bc0d100060ad41cb86210c36184c10680171f8200840ef8071052a010a00bc34516765054858859b0e81005606580670219004e005820d000603bc40580fd068e0d1418782b50622005c00981fd0212005442a802904160b6485d8551000e034200ac1fd1016188430d8765044e0aac1cc82bb0aa202ac8c180228027005c106800301de03f440586210c364fdc10380150026215412882270732070c18440178006202c00b93f7002a21543b2929a802f3f4c0e19284802b0284305400b800e002c0018613041a043420380ef2f0e0d141a3880b0c42186c043801527ee017c42a86e9044d00561a3839701a20d14122874d077a02ac2cf80af0359002e0018613041a04340778f7920e1000e0188017000e002c04e82dd080e0344322820d00062834406848f0032006c3fc80148037021c053801b2022415c03a80e10045005600c8017000e002c018809d05ba0834068864500061a3c00a8f79141a203412e803d006a0a140a687eb02ba533403a831914020bb41268109026d00d606887df2fae1fac09693bf2f9a503c0a24019802e001c0058031013a0b7410680d10c8a000c34780151ef20dd200ac0c10091000e00b820d000e00c404e800b21fe034416e864527c200f401d8407006a00641a283011ef2000c1278acf2b4e0ac44f1869f205e186438e80df10aa26344118329002a4d1c40f401584ba005407f809b013e4f8c1bc810f00810056824801506f2010618597708077005c003800b0062027406882dd0c8a00f410680a1020a43fc34f80190c3200ea01ac20d068e5bb4823402b86de03fa014c0a12f19008610680cb14a203f200fc20d0b15006600b800b013a007c8ea9075239600648e6401f802e002c04e820d000e43fa00cc059092e00aa00bc25d0106001c8f680170032001c8fc871f23e9005e01e820d002e007c00c800706e21c54082829b107600a401091ce805300f40998ebf005200d475080090f3e3a5201acb3517320f9400e8f231eb63c1a014d123007a048400e85cf0112541c74c40198062007c00b80d3041a086c04180f9017611dc2c8848f005200d41f0803b003247e201ac20d01a6020c23b821b01f202ec2c8808f091e283400f801709924d3c01a80970d7e00a4005803d055a010400788552c0a0d6c05a8365295e045c38c800917323c8a020c6ed0536006490c4035841a123c2ce85910436020c014815d02b604443ec803d00322154374933123aa56ac185858f0ee9005e10680830016005c10d80070022034c04780f927de02ea00bc007002200f407c800b041a020c23c8405207a029c00f80f5011600d47bc8041029a014400b8a5d0fc6188a028c5970a2e05840a0806a8083002c106808308f240f420280f901ea022c01a8f79003e01042cb8517021e0584035835f0d6a025c028855d00aa32c495e89ab00dd015610686230cfe036c19440518cf62414bc580ec8083029c10680bd002e29741898622806b029c007804903ca186425c80170d522152010d40b0191007e01080830062007c11080f5041a002c010806d007a00c400f829d080a009caf4846f01f209740419421006a15740308345029a01441ad83670082260435f805522ba458438f916480830534134804080a3053414e820d2bd24b9c020c77500fd009e14e83bd050d007e043800b00da0104070846f080a))) (q (ReplayFast.packedGroup 6 0xc004400584ba00a2001c00f09d9000601e825d00160004611800b007a005c004886f00090006005803d002e00241c785b7000a1afc00088290e3203cc09084fe80030004005803d002e002400286bf0e32006409081051d310006000800b007a005c00480032c6e3a52001c7cb001600f400b80090b6e001435f8031027e0bd40a48ddb1d3a564cac4899b01523a2493593431f2a35fc063800d0aee2dcc00187d08003006c005803d002e002400286bf0062564c4d28877133649acac48719005e138c08b80a9071e16dc65781191d12174c9a193451afe00047138e9d220e2d94006964501c9006e005803d002e002400286bf2b26269443b825d195e308a00bc00b007a0974007829b003e308c5e58c2d07de227c93180171c3a302a00bc01f007a00140418017029a00c4052829b131a1b74007880700161afc012825d055642ec00d842d0f7a00845d9401f803e00f40028083002e053401880a50536263436e800f100e002c35f80251d3a34541c58ae51c620aac85d801b085a1ef465680218aba024c1408068803f007c00b814d000a1b8c007800b007a522c010889f004613641f992690266031c0138e271afe0aac15c87bd103d009e00b814d000a003c005803d07de5b6467a8cd719ca02341554023801e002c01e82ff1d11008601883b3014a029c01e825d24d6498c7b8959529825484a8f8515018e02546be86f5004d007e14d814d001e203c005803d04ba02cc74c8c291d5e0fbc44f95351d1d005e007800b007a0a6c00b8d0d1d2a0fbc44f9263001600f412e8290802f0a6c005803d002e007c17a80ac803f0a6c007800b007a09746118bcb185a0fbc3c182f3113d005e005803d04ba005c0a68c28802f002c01e8017029a3a6200bc13f0536003c407800b007a00cc09c8d148027135400a4011874a27347d78f2280172e64005838104ba527c00e400b807a004c00f80211e460044005961b047a2152005c0110042004c00f801707023c8c002803d0006331400588552ae623e493580231cae0ac43dd9107065a27b47c38204804752a478640118042004c00f8f23000a192448280230056000c3b78cc50fde0042015c0070136001435f8025007a0974041880b0a2a586c5b982b501b2156c42a80c1072e279c01540238042004c00f8f23000e026c00286bf004a021c01e80310126024466280032c36028c0e54021802e008447c89908043008400b829b000a206c00f81db000e026c9358023000a1b7440386bf004a00c4041802d111a14540018349198e10b4049828101a100b601690bb1cb252a4787402d8062020c00183491f4e331a010c29b001e00f40cc401f84ba0074009803d003e3c8c007829b0331007e1d28031003e041414d86f31c163fe44e980c50ae602a472b90312176031c00185771989007e00f8031070204b41d280830ba618140ee8a251c1a36c472c89d301c22d9481880a9009655ba00fc031014a00147868f0f0dc6008a00bc25d0039004e12e801d074a27cc002c0070009002e19d8010800b020c00b80870996121400285b10242007c00583f5007a097400980210012003c14d814d058600b449a893b1272498c454829127820fbc28780e7069e2f2c2e98582805b58d4295884905c63772010c5b1024200f412e94f7195e227c451926312720084082963505210086b1a8ea0802700c4041801702c2021ca0d80050242007c0058407007a097401081050536097c00494f700263a3a010c0310106005ca728087099612140b0941b000a16c400f800b080e0fd401e825d00420fbc44f88a31152498c49c89a7129600240a6802d12223084b6992a318161dec091402d9d5e58ec424874304323792010c017000a007c00583f5007a0974010926b005a34546168e93001e4d0c16b91a91b1100b600583f5003e0014041801729ca00849318087099612142d8803d04ba24446108bcb2da64a8c605877b0069008601e889f126a4f04657837b00122e0c3a1963a802f00142d88121003e00f412e80a9018205f444f92630042005c5e58d150766530468440178016007c0028121004216c4054817d1152269c44f9263096202e407c8031080a101c1fa8087007a0974041894b0012005c06880af008e0a4200bc00b01f2021c01880050242053404d8807003e00842d880a902fa228c49c84b101e210141fa8015002e00942d0850d0a4d005e090871d002e08643a1852a802f00f4041812d239e44a40328017068100862d880a902fa22a44d380c1007a041414d800900f2526438c86d31a21001600f803d000a0a6c004802101520304ac486d31a15008612e801d007a007c00280a11d120a6c00481051d325b746ed80211afe4db49a18d0b115a56dc4508b43020e2d140014021807a0a6c00491a91a161b4c8fb4005807a007c56e825d003a3a740028d0b001e03040048e890302030c6ed91a91afd001600f8031001600f474e825d003a1014043808300423a5427f8e890f32499ca8f83f3026604f406389ad1afe389c937894b0012201c0a6803b099600142bb802d0432256c037403b814e00c407c84b1033a07f403d402184ba007400f803d1d3a04fc040401f870200c4005840507ea097400f802105362e6400e957311f249ac01d803f1e1a0e9430287311b5e04cc7f6817f01aa025a01fc0310016) (q (ReplayFast.packedGroup 4 0xe2c027926b1ee2244449c87810efa5ab4286848b0912149c09d80cc8027000c2ea870129e249a424384f11362004c43a40178006000401e8e7b1cfa0cbc18a4011800a000401e800900223a1c36880188023000c000803d031e39ec73e94f12c5e32ba005c003000200f473f8e8b1d4a22040c780391a19001600183a5070200040028801174e3d247d788f903520c6a002c0110536000c1d280011f5e3bd400183812ae623ec45083a51f5e002c00880172eda271c56d87c90152045c041829b000200f46a08e0b001a0d840428037038a0744a238005068a14fa008c003074a0e047d7801d0022006a00ec003070255cc47c9263074a00047d7801d003e5aec771401f80023bda00ec00f00060e947d780b12eda350a00bc105029a000c1d28381000200f47d78017174e03ec77b4017820a05341c080170037000c000803d01f63c1200bc003074a3ebc082814d002302c4797400b8016000c1d28381293e3ebc00b800f003602c4008401b80023bba00bc003070255cc47c92630002527c00b96bb01623b9200bc003074a000477e8ba71e750046bb68d4880170a6c001801100060e941c08001293e3ebc5d38eee800b00c405280a705620e5c01e87bb07822e445139581048e41347f987e48007097400e8001024200f40028c1f0e96) (ReplayFast.packedGroup 3 0x1600040018007027e001401e8009001a1364743400d800a001c005800909e20052004c003000200f473d8e93031e5924004814d1d1d002e0028001007a0a6c004800b1cf61fc4744400b800a00f4003829b001216dc00185cf0016220400681871a15002e01e8009000239f40828716800f002c0038005000200f4082829b2411002e0038005007a002c440800d020a0a6c68880092c6e342a006c003155e00f400780090002041438b874b1afe0034271400b800e001401e8105053648c2003c0050006000401e809b000e002c008800f029a01cc00b85b500262b5474482a11d1e3424090889f1146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40266 : (runProg 6 (evenMask 217) (s40266,get4 s40266 0) p40266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h56 h64 h72 h76 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40266 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u45 (R u29 Z3115 29) 45),Z6535,(R u1 Z7 1)⟩,⟨Z982,Z4251,(R (R Z7674 u24 24) u88 88),Z982⟩,⟨Z1736,Z5241,Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R Z5627 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u12 Z150 12),Z3355,(R (R Z6824 u24 24) u88 88),(R u12 Z150 12)⟩,⟨(R Z1169 u24 24),(R Z4442 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1869,Z5330,Z1869,Z1869⟩,⟨Z2628,Z5720,Z2628,Z2628⟩⟩,⟨⟨Z406,Z3618,(R Z7138 u44 44),Z406⟩,⟨(R Z1384 u28 28),Z4551,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2052 u8 8),Z5452,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u56 Z2795 56),Z5809,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3845,(R Z7494 u44 44),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4687,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2307 45),Z5536,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3004,Z6094,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3198 128),Z6571,(R u65 Z32 65)⟩,⟨Z1023,Z4296,(R Z7721 u28 28),Z1023⟩,⟨Z1784,(R Z5260 u103 103),Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z5653,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3452,Z6850,(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),Z4470,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,(R Z5365 u103 103),Z1937,Z1937⟩,⟨(R Z2677 u120 120),Z5740,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3656,(R (R Z7230 u24 24) u88 88),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1408,Z4588,Z1408,Z1408⟩,⟨Z2153,Z5472,Z2153,Z2153⟩,⟨(R u56 Z2852 56),(R Z5838 u106 106),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3876,Z7522,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),Z4723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),(R Z5561 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3028,Z6270,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3293 128),Z6606,(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),Z4346,(R Z7776 u44 44),(R u29 Z1057 29)⟩,⟨Z1819,Z5279,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z5675,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3498,Z6950,(R u72 Z289 72)⟩,⟨Z1316,Z4508,Z1316,Z1316⟩,⟨Z1968,(R Z5398 u106 106),Z1968,Z1968⟩,⟨(R u56 Z2736 56),(R Z5763 u103 103),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u12 Z520 12),Z3719,Z7251,(R u12 Z520 12)⟩,⟨(R Z1462 u76 76),(R Z4630 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2217,(R Z5492 u106 106),Z2217,Z2217⟩,⟨Z2942,Z5868,Z2942,Z2942⟩⟩,⟨⟨Z907,Z3963,(R (R Z7574 u24 24) u88 88),Z907⟩,⟨(R u93 Z1592 93),Z5206,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,Z5585,Z2382,Z2382⟩,⟨Z3047,(R (R (R Z6450 u24 24) u28 28) u88 88),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3318,Z6666,(R u1 Z102 1)⟩,⟨Z1128,(R Z4392 u103 103),Z1128,Z1128⟩,⟨Z1852,Z5298,Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z5699,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3563,Z7082,(R u72 Z329 72)⟩,⟨Z1350,(R Z4527 u106 106),Z1350,Z1350⟩,⟨Z1996,Z5429,Z1996,Z1996⟩,⟨Z2770,Z5788,Z2770,Z2770⟩⟩,⟨⟨(R Z563 u76 76),Z3765,(R (R Z7337 u24 24) u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),(R Z4655 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,Z5516,Z2241,Z2241⟩,⟨Z2971,Z6012,Z2971,Z2971⟩⟩,⟨⟨Z936,(R Z4223 u103 103),(R (R Z7646 u24 24) u88 88),Z936⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5223,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2435,Z5605,Z2435,Z2435⟩,⟨(R u128 Z3084 128),(R (R Z6479 u24 24) u88 88),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3147 93) 109),(R Z6542 u44 44),(R u65 Z19 65)⟩,⟨Z986,Z4262,(R Z7692 u28 28),Z986⟩,⟨Z1754,Z5246,Z1754,Z1754⟩,⟨(R u49 Z2502 49),(R Z5633 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3373,(R (R Z6832 u28 28) u44 44),(R u72 Z173 72)⟩,⟨(R Z1173 u24 24),Z4449,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z1879 45),Z5341,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2646 56),(R (R Z5725 u103 103) u106 106),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z429 u13 13),Z3633,(R Z7154 u44 44),(R Z429 u13 13)⟩,⟨Z1391,(R Z4557 u103 103),Z1391,Z1391⟩,⟨(R u72 Z2074 72),(R Z5456 u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2807,(R (R Z5818 u103 103) u106 106),Z2807,Z2807⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3854,(R (R Z7503 u24 24) u88 88),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),Z4692,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z5541,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3008,(R (R Z6124 u24 24) u88 88),Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3211,(R Z6576 u44 44),(R u1 Z37 1)⟩,⟨Z1030,Z4320,Z7736,Z1030⟩,⟨Z1789,Z5265,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z5657,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3458,(R Z6863 u44 44),Z247⟩,⟨(R u29 Z1260 29),(R Z4482 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1946,Z5370,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z5745,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3677,(R (R Z7234 u24 24) u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨Z1412,Z4602,Z1412,Z1412⟩,⟨(R Z2159 u44 44),Z5476,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z5845 u106 106),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3880,(R Z7532 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z4731,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),(R Z5566 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3032,(R (R Z6356 u24 24) u88 88),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3300 128),Z6622,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4358,(R Z7797 u44 44),(R u93 Z1077 93)⟩,⟨Z1825,Z5284,Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R Z5681 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3512,(R (R (R Z6971 u24 24) u28 28) u88 88),Z314⟩,⟨(R Z1329 u28 28),Z4513,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z1973,Z5403,Z1973,Z1973⟩,⟨Z2743,(R Z5768 u106 106),Z2743,Z2743⟩⟩,⟨⟨Z531,Z3735,(R Z7274 u44 44),Z531⟩,⟨(R u29 Z1468 29),(R Z4640 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z5498,Z2224,Z2224⟩,⟨Z2950,Z5968,Z2950,Z2950⟩⟩,⟨⟨Z922,Z4196,(R (R (R Z7633 u24 24) u28 28) u88 88),Z922⟩,⟨Z1604,Z5210,Z1604,Z1604⟩,⟨(R u45 Z2386 45),Z5589,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3051,(R (R Z6456 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R Z6757 u44 44),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z4404,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1856,Z5304,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z5707,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3575,Z7086,Z340⟩,⟨Z1355,Z4532,Z1355,Z1355⟩,⟨Z2003,(R Z5435 u103 103),Z2003,Z2003⟩,⟨Z2780,(R Z5793 u103 103),Z2780,Z2780⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3774,(R (R Z7346 u28 28) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1491 93),(R Z4666 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5523,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2985,Z6030,Z2985,Z2985⟩⟩,⟨⟨Z954,(R Z4227 u106 106),(R (R Z7654 u24 24) u88 88),Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5228 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5612,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3088,(R (R Z6486 u24 24) u88 88),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3179 u64 64),Z6547,(R u65 Z23 65)⟩,⟨Z993,Z4274,(R Z7707 u28 28),Z993⟩,⟨Z1761,(R Z5251 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z5640,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3385,Z6839,(R u72 Z180 72)⟩,⟨Z1190,Z4458,Z1190,Z1190⟩,⟨(R u109 Z1906 109),Z5350,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2663,(R Z5730 u103 103),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z446 65),Z3641,(R (R Z7203 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1395,(R Z4563 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2095 45),Z5461,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2835 u120 120),(R Z5823 u103 103),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z750 u13 13),Z3860,(R (R Z7507 u24 24) u88 88),(R Z750 u13 13)⟩,⟨(R u93 Z1527 93),Z4702,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z5549,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3015,(R Z6192 u28 28),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3235 u64 64),Z6586,(R u1 Z41 1)⟩,⟨(R Z1037 u88 88),Z4329,Z7745,(R Z1037 u88 88)⟩,⟨Z1801,(R Z5269 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2525 49),Z5662,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3464,Z6887,(R u14 Z265 14)⟩,⟨(R u93 Z1281 93),Z4489,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,(R Z5374 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z5752,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3704,(R Z7240 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1444,Z4620,Z1444,Z1444⟩,⟨Z2203,(R (R Z5481 u103 103) u106 106),Z2203,Z2203⟩,⟨(R u49 Z2901 49),Z5854,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3884,(R Z7550 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5196,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5571 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3037,Z6367,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3309 128),(R Z6634 u44 44),Z88⟩,⟨Z1091,Z4370,Z1091,Z1091⟩,⟨Z1834,(R Z5289 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R Z5686 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,Z3528,(R Z7002 u44 44),Z318⟩,⟨Z1337,Z4517,Z1337,Z1337⟩,⟨Z1981,Z5410,Z1981,Z1981⟩,⟨(R u56 Z2748 56),(R Z5773 u106 106),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z555,Z3756,Z7310,Z555⟩,⟨(R u29 Z1473 29),(R Z4647 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z5506,Z2232,Z2232⟩,⟨Z2959,Z5992,Z2959,Z2959⟩⟩,⟨⟨Z927,Z4208,(R (R (R Z7637 u24 24) u28 28) u88 88),Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5214 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2396 45),Z5596,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z6464 u24 24) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3331,(R (R Z6806 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1146,Z4418,Z1146,Z1146⟩,⟨Z1860,Z5311,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z5711,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3594,Z7093,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1359,Z4536,Z1359,Z1359⟩,⟨(R u56 Z2033 56),Z5441,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2784 u120 120),(R Z5797 u106 106),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3801,(R Z7363 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z4670 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5527,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2994,Z6050,Z2994,Z2994⟩⟩,⟨⟨Z962,Z4236,(R (R Z7662 u24 24) u88 88),Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5233,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5618 u106 106),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3092,(R (R Z6506 u28 28) u44 44),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3183,Z6560,(R u65 Z27 65)⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z4284 u103 103),(R (R Z7714 u28 28) u44 44),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1770,Z5256,Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z5645,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3434,Z6843,(R u1 Z200 1)⟩,⟨(R Z1195 u88 88),Z4465,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1930,Z5358,Z1930,Z1930⟩,⟨Z2670,(R Z5735 u106 106),Z2670,Z2670⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3647,(R (R Z7215 u24 24) u88 88),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1403,Z4572,Z1403,Z1403⟩,⟨(R u109 Z2128 109),(R Z5465 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2839 u103 103),(R Z5830 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z776,Z3868,(R Z7512 u28 28),Z776⟩,⟨(R u93 Z1533 93),Z4706,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),Z5557,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3020,(R (R Z6248 u24 24) u88 88),Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3245 128),Z6595,(R u1 Z45 1)⟩,⟨(R Z1041 u88 88),(R Z4338 u103 103),(R Z7750 u44 44),(R Z1041 u88 88)⟩,⟨(R Z1814 u103 103),Z5275,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z5671,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3489,Z6918,(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),Z4496,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,(R (R Z5390 u103 103) u106 106),Z1963,Z1963⟩,⟨(R u113 Z2720 113),Z5759,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3710,(R Z7244 u28 28),(R u12 Z516 12)⟩,⟨Z1452,(R Z4625 u103 103),Z1452,Z1452⟩,⟨(R Z2210 u44 44),(R Z5486 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2927 113),Z5861,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z895,Z3931,(R (R Z7570 u24 24) u88 88),Z895⟩,⟨(R u93 Z1582 93),(R Z5200 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z5578,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3043,Z6414,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R Z3314 u120 120) 128),(R Z6643 u44 44),(R u1 Z92 1)⟩,⟨Z1114,Z4380,Z1114,Z1114⟩,⟨Z1846,(R Z5293 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2576 49),(R Z5692 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3540,Z7039,(R Z322 u8 8)⟩,⟨Z1346,(R Z4523 u103 103),Z1346,Z1346⟩,⟨Z1987,Z5422,Z1987,Z1987⟩,⟨Z2752,Z5780,Z2752,Z2752⟩⟩,⟨⟨(R Z559 u76 76),Z3761,(R (R (R Z7332 u24 24) u28 28) u88 88),(R Z559 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4651 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2237,Z5512,Z2237,Z2237⟩,⟨Z2965,(R Z6002 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z931,Z4215,(R (R (R Z7641 u24 24) u28 28) u88 88),Z931⟩,⟨(R u128 Z1639 128),Z5219,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2411 109),(R Z5600 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z6472 u24 24) u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R (R Z6820 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1161,Z4426,Z1161,Z1161⟩,⟨Z1865,Z5322,Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z5716,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3614,(R (R Z7113 u24 24) u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1380,Z4546,Z1380,Z1380⟩,⟨Z2041,(R Z5446 u103 103),Z2041,Z2041⟩,⟨(R u56 Z2790 56),Z5804,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u14 Z689 14),Z3827,(R Z7379 u44 44),(R u14 Z689 14)⟩,⟨(R u93 Z1499 93),Z4676,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2300 45),Z5532,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u106 106),Z6062,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z970,Z4246,(R (R (R Z7669 u24 24) u44 44) u88 88),Z970⟩,⟨Z1729,Z5237,Z1729,Z1729⟩,⟨(R u128 Z2478 128),Z5623,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3096 128),(R Z6522 u28 28),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3121 29) 45),Z6536,(R u1 Z8 1)⟩,⟨Z983,Z4252,(R (R Z7678 u24 24) u88 88),Z983⟩,⟨Z1737,Z5242,Z1737,Z1737⟩,⟨(R u49 Z2493 49),(R Z5629 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3357,(R (R Z6825 u24 24) u88 88),(R u12 Z156 12)⟩,⟨(R Z1170 u24 24),(R Z4443 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1870,Z5335,Z1870,Z1870⟩,⟨(R u56 Z2633 56),Z5722,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3619,(R Z7145 u44 44),(R u1 Z408 1)⟩,⟨(R Z1385 u28 28),Z4552,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2067,Z5453,Z2067,Z2067⟩,⟨(R u56 Z2796 56),Z5810,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3847,Z7495,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1504 29),Z4688,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5537,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3005,Z6114,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3199 128),Z6572,(R u65 Z34 65)⟩,⟨Z1024,Z4306,Z7733,Z1024⟩,⟨Z1786,(R Z5261 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2516 113),Z5654,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3454,Z6851,(R u65 Z232 65)⟩,⟨Z1200,Z4472,Z1200,Z1200⟩,⟨Z1940,(R Z5366 u106 106),Z1940,Z1940⟩,⟨Z2678,Z5741,Z2678,Z2678⟩⟩,⟨⟨(R u12 Z475 12),Z3668,(R (R (R Z7231 u24 24) u44 44) u88 88),(R u12 Z475 12)⟩,⟨Z1409,(R Z4592 u103 103),Z1409,Z1409⟩,⟨Z2156,(R Z5473 u103 103),Z2156,Z2156⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z5841 u106 106),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z830,Z3877,(R Z7524 u44 44),Z830⟩,⟨(R u29 Z1555 29),Z4726,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,(R Z5563 u103 103),Z2329,Z2329⟩,⟨Z3029,Z6278,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3294 128),Z6608,(R u65 Z66 65)⟩,⟨Z1065,Z4349,(R Z7777 u44 44),Z1065⟩,⟨Z1821,Z5280,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z5678,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3500,(R Z6952 u44 44),Z292⟩,⟨Z1317,Z4510,Z1317,Z1317⟩,⟨Z1969,(R Z5400 u106 106),Z1969,Z1969⟩,⟨(R u56 Z2737 56),(R Z5765 u103 103),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u12 Z521 12),Z3722,(R Z7265 u44 44),(R u12 Z521 12)⟩,⟨(R Z1463 u76 76),(R Z4631 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2220,(R Z5493 u106 106),Z2220,Z2220⟩,⟨Z2946,Z5879,Z2946,Z2946⟩⟩,⟨⟨Z908,Z3970,(R Z7580 u28 28),Z908⟩,⟨(R u93 Z1593 93),Z5207,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z5586,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3048,(R (R (R Z6451 u24 24) u28 28) u88 88),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3319,Z6694,(R u1 Z103 1)⟩,⟨Z1138,(R Z4396 u106 106),Z1138,Z1138⟩,⟨Z1853,Z5300,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z5700,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3564,(R (R Z7083 u24 24) u88 88),(R u72 Z331 72)⟩,⟨Z1351,(R Z4528 u106 106),Z1351,Z1351⟩,⟨Z1998,Z5430,Z1998,Z1998⟩,⟨Z2777,(R (R Z5789 u103 103) u106 106),Z2777,Z2777⟩⟩,⟨⟨Z564,Z3767,(R (R Z7338 u24 24) u88 88),Z564⟩,⟨(R u93 Z1488 93),(R Z4656 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2273,Z5519,Z2273,Z2273⟩,⟨Z2976,Z6016,Z2976,Z2976⟩⟩,⟨⟨Z941,(R Z4224 u103 103),(R (R Z7648 u24 24) u88 88),Z941⟩,⟨Z1659,Z5225,Z1659,Z1659⟩,⟨(R (R Z2456 u44 44) u64 64),Z5606,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u128 Z3085 128),(R (R Z6480 u24 24) u88 88),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3150 93) 109),(R Z6543 u44 44),(R u65 Z20 65)⟩,⟨Z988,Z4265,(R (R Z7698 u28 28) u44 44),Z988⟩,⟨Z1757,Z5247,Z1757,Z1757⟩,⟨(R u49 Z2504 49),(R Z5636 u106 106),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3375,(R Z6833 u28 28),(R u72 Z174 72)⟩,⟨Z1174,Z4450,Z1174,Z1174⟩,⟨(R u45 Z1880 45),Z5343,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2647 56),(R Z5726 u103 103),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3635,(R (R Z7176 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1392,(R Z4558 u103 103),Z1392,Z1392⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5457 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2828,(R (R Z5820 u103 103) u106 106),Z2828,Z2828⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3855,(R (R Z7504 u24 24) u88 88),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4698,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2316 109),Z5542,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3009,(R (R Z6186 u24 24) u88 88),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3232 u64 64),Z6578,(R u1 Z38 1)⟩,⟨Z1031,Z4322,Z7737,Z1031⟩,⟨Z1791,Z5266,Z1791,Z1791⟩,⟨(R u113 Z2521 113),Z5658,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3460,(R Z6865 u44 44),(R u14 Z255 14)⟩,⟨(R u29 Z1266 29),(R Z4484 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1948,Z5371,Z1948,Z1948⟩,⟨(R u49 Z2687 49),Z5746,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3680,(R (R Z7235 u24 24) u88 88),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1440,Z4604,Z1440,Z1440⟩,⟨(R Z2160 u44 44),Z5478,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z5846 u106 106),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3881,Z7533,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z4732,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5567 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3033,(R Z6358 u28 28),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3302 128),(R Z6630 u44 44),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z4364,(R Z7798 u44 44),(R u93 Z1082 93)⟩,⟨Z1828,(R (R Z5285 u103 103) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2554 113),(R Z5682 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z315,Z3517,(R (R (R Z6975 u24 24) u44 44) u88 88),Z315⟩,⟨(R Z1330 u28 28),Z4514,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1974,Z5406,Z1974,Z1974⟩,⟨(R u56 Z2745 56),(R Z5769 u106 106),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z550,Z3737,(R Z7275 u44 44),Z550⟩,⟨(R u29 Z1469 29),(R Z4642 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z5500,Z2225,Z2225⟩,⟨Z2953,Z5980,Z2953,Z2953⟩⟩,⟨⟨Z923,Z4200,(R (R (R Z7634 u24 24) u28 28) u88 88),Z923⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨(R u45 Z2393 45),(R Z5590 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3052,(R (R Z6458 u24 24) u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,(R Z6768 u28 28),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z4410,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1857,Z5305,Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z5708,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3578,(R Z7088 u44 44),Z343⟩,⟨Z1356,Z4533,Z1356,Z1356⟩,⟨Z2030,(R Z5436 u106 106),Z2030,Z2030⟩,⟨(R Z2781 u120 120),(R Z5794 u103 103),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3793,(R Z7348 u28 28),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1492 93),(R Z4667 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5524 u103 103),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2987,Z6034,Z2987,Z2987⟩⟩,⟨⟨Z955,(R Z4228 u106 106),(R (R Z7656 u24 24) u88 88),Z955⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5229,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5615,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3089 128),(R (R Z6488 u24 24) u88 88),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3180 u64 64),Z6548,(R u65 Z24 65)⟩,⟨Z999,Z4278,(R Z7708 u28 28),Z999⟩,⟨(R Z1762 u106 106),Z5252,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2508 113),Z5641,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3403,Z6840,(R u72 Z186 72)⟩,⟨Z1191,Z4461,Z1191,Z1191⟩,⟨(R u109 Z1917 109),Z5352,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2664,(R Z5731 u103 103),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z447 65),Z3642,(R Z7204 u28 28),(R u65 Z447 65)⟩,⟨Z1396,(R Z4564 u106 106),Z1396,Z1396⟩,⟨Z2107,Z5462,Z2107,Z2107⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5826 u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z755 80),Z3861,(R (R Z7508 u24 24) u88 88),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z4703,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),(R Z5551 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3016,Z6194,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,Z6587,(R u1 Z42 1)⟩,⟨(R Z1038 u88 88),Z4332,Z7746,(R Z1038 u88 88)⟩,⟨Z1811,(R Z5270 u106 106),Z1811,Z1811⟩,⟨(R u49 Z2526 49),(R Z5664 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3465,(R (R Z6905 u24 24) u88 88),(R u14 Z267 14)⟩,⟨(R u93 Z1286 93),Z4490,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z5377,Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R Z5753 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3706,(R (R Z7241 u28 28) u44 44),Z512⟩,⟨Z1446,(R (R Z4622 u103 103) u106 106),Z1446,Z1446⟩,⟨Z2205,(R Z5482 u103 103),Z2205,Z2205⟩,⟨(R u49 Z2902 49),Z5855,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3885,(R (R (R Z7567 u24 24) u28 28) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5197,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2337 45),Z5574,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3038,(R (R Z6402 u24 24) u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R Z3311 u120 120) 128),(R Z6635 u44 44),(R u1 Z89 1)⟩,⟨Z1095,Z4374,Z1095,Z1095⟩,⟨Z1837,(R Z5290 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z5687 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z319,Z3531,(R Z7009 u44 44),Z319⟩,⟨Z1341,Z4520,Z1341,Z1341⟩,⟨Z1983,Z5411,Z1983,Z1983⟩,⟨(R u56 Z2749 56),Z5774,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z556,Z3758,Z7311,Z556⟩,⟨(R u29 Z1474 29),(R Z4648 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,Z5507,Z2233,Z2233⟩,⟨Z2961,Z5996,Z2961,Z2961⟩⟩,⟨⟨Z928,Z4210,(R (R (R Z7638 u24 24) u28 28) u88 88),Z928⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5215 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2397 45),Z5597,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z6466 u24 24) u44 44) u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,(R Z6811 u44 44),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z4420,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1861,Z5312,Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z5712,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3595,(R (R Z7095 u24 24) u88 88),(R u72 Z383 72)⟩,⟨Z1360,Z4542,Z1360,Z1360⟩,⟨Z2035,Z5442,Z2035,Z2035⟩,⟨(R Z2786 u120 120),(R Z5799 u106 106),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3806,(R Z7370 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z4671 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5529,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u106 106),(R (R Z6054 u24 24) u88 88),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z967,Z4242,(R (R Z7663 u24 24) u88 88),Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5234,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 Z2473 128),Z5619,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3093,(R (R Z6508 u28 28) u44 44),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3195 128),Z6562,(R u65 Z28 65)⟩,⟨Z1017,(R Z4286 u106 106),(R (R Z7715 u28 28) u44 44),Z1017⟩,⟨Z1771,Z5257,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z5646,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3436,Z6844,(R u1 Z207 1)⟩,⟨(R Z1196 u88 88),Z4466,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1931,Z5361,Z1931,Z1931⟩,⟨Z2674,(R Z5736 u106 106),Z2674,Z2674⟩⟩,⟨⟨(R u14 Z465 14),Z3649,(R Z7216 u28 28),(R u14 Z465 14)⟩,⟨Z1404,Z4579,Z1404,Z1404⟩,⟨(R Z2133 u106 106),Z5467,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u56 Z2841 56),(R Z5831 u103 103),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z3873,(R Z7513 u28 28),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1535 93),Z4707,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2324 109),Z5558,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3023,(R Z6250 u28 28),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3246 128),(R Z6602 u44 44),(R u65 Z62 65)⟩,⟨Z1042,(R Z4340 u103 103),(R Z7751 u44 44),Z1042⟩,⟨Z1815,Z5276,Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R Z5672 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3491,Z6946,Z283⟩,⟨(R u93 Z1299 93),Z4502,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1964,(R Z5391 u103 103),Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z5760,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3715,(R Z7245 u28 28),(R u12 Z517 12)⟩,⟨Z1454,(R Z4626 u103 103),Z1454,Z1454⟩,⟨(R Z2211 u44 44),(R Z5487 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2933 113),Z5862,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z896,(R Z3942 u103 103),(R (R (R Z7571 u24 24) u44 44) u88 88),Z896⟩,⟨(R u93 Z1583 93),(R Z5201 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),Z5579,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3044,Z6426,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 (R Z3315 u120 120) 128),(R Z6646 u44 44),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4381,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,(R Z5295 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z5693,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3542,(R Z7042 u28 28),(R Z323 u8 8)⟩,⟨Z1347,(R Z4524 u103 103),Z1347,Z1347⟩,⟨Z1990,(R Z5424 u106 106),Z1990,Z1990⟩,⟨Z2754,Z5781,Z2754,Z2754⟩⟩,⟨⟨(R Z560 u76 76),Z3762,(R (R Z7334 u24 24) u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R Z4652 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,(R Z5513 u103 103),Z2238,Z2238⟩,⟨Z2967,(R Z6003 u44 44),Z2967,Z2967⟩⟩,⟨⟨Z932,Z4216,(R (R Z7643 u24 24) u88 88),Z932⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5220,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2420 109),(R Z5601 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3079 128),(R (R Z6474 u24 24) u88 88),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨Z139,Z3341,(R (R Z6821 u24 24) u88 88),Z139⟩,⟨Z1165,Z4428,Z1165,Z1165⟩,⟨Z1866,Z5325,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z5717 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3615,(R (R Z7116 u24 24) u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1381 u28 28),Z4547,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u56 Z2042 56),(R Z5447 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2791 56),Z5805,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3829,(R (R Z7489 u24 24) u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1500,Z4682,Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z5533,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z6070,Z2999,Z2999⟩⟩,⟨⟨Z971,Z4247,(R (R (R Z7670 u24 24) u44 44) u88 88),Z971⟩,⟨Z1730,Z5238,Z1730,Z1730⟩,⟨(R u80 Z2479 80),Z5624,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3097 128),(R Z6524 u28 28),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u45 (R u29 Z3125 29) 45),Z6538,(R u1 Z14 1)⟩,⟨Z984,Z4254,(R (R Z7690 u28 28) u44 44),Z984⟩,⟨Z1750,Z5244,Z1750,Z1750⟩,⟨(R u49 Z2497 49),(R Z5630 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3359,(R Z6830 u28 28),(R u12 Z161 12)⟩,⟨(R Z1171 u24 24),(R Z4444 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1871,Z5338,Z1871,Z1871⟩,⟨Z2637,Z5723,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z414 1),Z3620,(R Z7152 u44 44),(R u1 Z414 1)⟩,⟨Z1388,Z4553,Z1388,Z1388⟩,⟨(R u72 Z2069 72),Z5454,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2797 56),Z5816,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z724,Z3848,(R (R (R Z7501 u24 24) u28 28) u88 88),Z724⟩,⟨(R u29 Z1505 29),Z4690,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z5539,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3006,Z6118,Z3006,Z3006⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3200 128),(R Z6574 u44 44),Z35⟩,⟨Z1025,Z4310,(R Z7734 u44 44),Z1025⟩,⟨Z1787,Z5262,Z1787,Z1787⟩,⟨(R u113 Z2517 113),(R Z5655 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3455,(R Z6856 u44 44),(R u65 Z239 65)⟩,⟨Z1254,Z4474,Z1254,Z1254⟩,⟨Z1943,Z5367,Z1943,Z1943⟩,⟨(R Z2679 u120 120),Z5742,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u14 Z476 14),Z3672,(R (R Z7232 u24 24) u88 88),(R u14 Z476 14)⟩,⟨Z1410,(R Z4594 u106 106),Z1410,Z1410⟩,⟨(R Z2157 u44 44),(R Z5474 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z5842 u106 106),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3878,Z7525,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z4727,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),(R Z5564 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3030,(R (R Z6354 u24 24) u88 88),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3296 128),Z6614,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4350,(R Z7778 u44 44),(R u93 Z1070 93)⟩,⟨Z1822,Z5282,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z5679,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3505,Z6957,(R Z298 u78 78)⟩,⟨Z1327,Z4511,Z1327,Z1327⟩,⟨Z1971,(R Z5401 u106 106),Z1971,Z1971⟩,⟨(R u56 Z2738 56),(R Z5766 u103 103),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u12 Z522 12),Z3724,Z7269,(R u12 Z522 12)⟩,⟨(R Z1464 u76 76),(R Z4632 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2221,Z5494,Z2221,Z2221⟩,⟨Z2947,(R (R Z5907 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨Z920,Z4190,(R Z7605 u44 44),Z920⟩,⟨(R u93 Z1594 93),Z5208,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2384 45),Z5587,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3049,(R (R (R Z6452 u24 24) u28 28) u88 88),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,(R (R Z6752 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1139,Z4398,Z1139,Z1139⟩,⟨Z1854,Z5301,Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z5701,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3566,(R Z7084 u28 28),(R u72 Z332 72)⟩,⟨Z1353,Z4530,Z1353,Z1353⟩,⟨Z1999,Z5432,Z1999,Z1999⟩,⟨Z2778,(R Z5790 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z567 12),Z3771,(R (R Z7339 u24 24) u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1489 93),(R Z4662 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2276,Z5520,Z2276,Z2276⟩,⟨Z2979,Z6020,Z2979,Z2979⟩⟩,⟨⟨Z943,(R Z4225 u106 106),(R (R Z7652 u24 24) u88 88),Z943⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5226,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5607,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3086,(R (R Z6482 u24 24) u88 88),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3151 93) 109),(R Z6544 u44 44),(R u65 Z21 65)⟩,⟨Z989,Z4270,(R Z7699 u28 28),Z989⟩,⟨(R Z1759 u106 106),Z5248,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2505 49),(R Z5637 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,Z3382,(R Z6834 u28 28),Z177⟩,⟨Z1186,Z4451,Z1186,Z1186⟩,⟨Z1894,(R Z5345 u106 106),Z1894,Z1894⟩,⟨Z2652,(R Z5727 u103 103),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z440 65),Z3637,(R Z7177 u28 28),(R u65 Z440 65)⟩,⟨Z1393,(R Z4559 u103 103),Z1393,Z1393⟩,⟨Z2083,Z5458,Z2083,Z2083⟩,⟨Z2831,(R (R Z5821 u103 103) u106 106),Z2831,Z2831⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3857,(R (R (R Z7505 u24 24) u44 44) u88 88),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z4699,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),(R Z5543 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,(R Z6190 u28 28),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3233 u64 64),Z6579,(R u1 Z39 1)⟩,⟨Z1035,Z4326,(R Z7741 u44 44),Z1035⟩,⟨Z1799,Z5267,Z1799,Z1799⟩,⟨Z2522,Z5660,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z256 14),Z3462,(R Z6866 u44 44),(R u14 Z256 14)⟩,⟨(R u29 Z1267 29),(R Z4486 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1951,Z5372,Z1951,Z1951⟩,⟨(R u49 Z2694 49),Z5750,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3684,(R (R Z7236 u24 24) u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1441,Z4612,Z1441,Z1441⟩,⟨(R Z2162 u44 44),Z5479,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z5851 u106 106),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3882,(R Z7546 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5193,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),(R Z5569 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R Z6360 u28 28),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3303 128),(R Z6631 u44 44),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z4366,(R Z7820 u44 44),(R u93 Z1083 93)⟩,⟨Z1830,(R Z5286 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2555 113),(R Z5684 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z316,Z3522,(R (R Z6977 u24 24) u88 88),Z316⟩,⟨(R Z1333 u28 28),Z4515,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z1975,Z5407,Z1975,Z1975⟩,⟨(R u56 Z2746 56),(R Z5771 u106 106),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z551,Z3738,(R (R Z7308 u24 24) u88 88),Z551⟩,⟨(R u29 Z1470 29),(R Z4643 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z5501,Z2229,Z2229⟩,⟨Z2957,(R (R Z5982 u24 24) u88 88),Z2957,Z2957⟩⟩,⟨⟨Z924,Z4202,(R (R (R Z7635 u24 24) u28 28) u88 88),Z924⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5212,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2394 45),Z5592,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,(R (R Z6460 u24 24) u88 88),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,(R (R Z6794 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z4416,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1858,Z5306,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z5709 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3589,Z7089,(R Z352 u103 103)⟩,⟨Z1357,Z4534,Z1357,Z1357⟩,⟨Z2031,Z5437,Z2031,Z2031⟩,⟨(R Z2782 u120 120),(R Z5795 u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3794,(R Z7349 u28 28),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1493 93),(R Z4668 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5525 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2990,Z6038,Z2990,Z2990⟩⟩,⟨⟨Z959,Z4230,(R (R (R Z7660 u24 24) u44 44) u88 88),Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5230,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5616,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3090 128),(R Z6502 u28 28),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3181 u64 64),Z6554,(R u65 Z25 65)⟩,⟨Z1005,Z4280,(R (R Z7712 u28 28) u44 44),Z1005⟩,⟨(R Z1763 u106 106),Z5253,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2509 113),Z5642,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3432,(R Z6841 u44 44),(R Z191 u76 76)⟩,⟨Z1192,Z4462,Z1192,Z1192⟩,⟨(R Z1920 u103 103),(R Z5356 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2668,(R Z5732 u106 106),Z2668,Z2668⟩⟩,⟨⟨Z455,Z3644,Z7206,Z455⟩,⟨Z1400,Z4569,Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z5463,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z5827 u103 103),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z756 80),Z3864,(R (R Z7509 u24 24) u88 88),(R u80 Z756 80)⟩,⟨(R u93 Z1530 93),Z4704,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z5554,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3018,Z6238,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3242 128),Z6591,(R u1 Z43 1)⟩,⟨Z1039,Z4334,(R Z7748 u44 44),Z1039⟩,⟨(R Z1812 u103 103),Z5272,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),(R Z5665 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3467,(R Z6906 u28 28),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),Z4494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5381,Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z5756,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3707,(R Z7242 u28 28),(R u12 Z513 12)⟩,⟨Z1448,(R (R Z4623 u103 103) u106 106),Z1448,Z1448⟩,⟨Z2206,(R Z5483 u103 103),Z2206,Z2206⟩,⟨(R u49 Z2907 49),Z5856,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z883,Z3886,(R (R Z7568 u24 24) u88 88),Z883⟩,⟨(R u93 Z1580 93),Z5198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5575,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3041,(R (R Z6404 u24 24) u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 (R Z3312 u120 120) 128),(R Z6638 u44 44),(R u1 Z90 1)⟩,⟨Z1101,Z4377,Z1101,Z1101⟩,⟨(R Z1839 u44 44),(R Z5291 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2574,(R Z5688 u106 106),Z2574,Z2574⟩⟩,⟨⟨Z320,Z3536,(R Z7016 u44 44),Z320⟩,⟨Z1342,(R Z4521 u103 103),Z1342,Z1342⟩,⟨Z1984,Z5419,Z1984,Z1984⟩,⟨(R u56 Z2750 56),Z5776,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z557,Z3759,Z7314,Z557⟩,⟨(R u29 Z1476 29),(R Z4649 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2235,Z5508,Z2235,Z2235⟩,⟨Z2962,Z5998,Z2962,Z2962⟩⟩,⟨⟨Z929,Z4211,(R (R (R Z7639 u24 24) u28 28) u88 88),Z929⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5216,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2398 45),Z5598,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R (R Z6468 u24 24) u44 44) u88 88),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3335,(R (R (R Z6818 u24 24) u28 28) u88 88),(R u65 Z128 65)⟩,⟨Z1148,Z4422,Z1148,Z1148⟩,⟨Z1863,Z5316,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z5714,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3596,(R (R (R Z7107 u24 24) u28 28) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1374,Z4543,Z1374,Z1374⟩,⟨(R u56 Z2036 56),Z5443,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2787,(R Z5800 u106 106),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3823,(R Z7377 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z4672 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z5530,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u106 106),(R (R Z6056 u24 24) u88 88),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z968,Z4243,(R (R (R Z7667 u24 24) u44 44) u88 88),Z968⟩,⟨Z1712,Z5235,Z1712,Z1712⟩,⟨(R u80 Z2476 80),Z5620,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3094,(R Z6514 u28 28),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 Z3196 128),Z6563,(R u65 Z30 65)⟩,⟨Z1018,Z4293,(R (R Z7716 u28 28) u44 44),Z1018⟩,⟨Z1782,Z5258,Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z5650,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3439,Z6848,(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z4467,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1934,Z5362,Z1934,Z1934⟩,⟨(R Z2675 u120 120),(R Z5737 u106 106),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3651,(R (R (R Z7227 u24 24) u28 28) u88 88),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1406,Z4583,Z1406,Z1406⟩,⟨Z2144,Z5468,Z2144,Z2144⟩,⟨(R u56 Z2843 56),(R Z5836 u103 103),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3874,(R (R Z7515 u28 28) u44 44),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1552 u78 78),Z4708,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2325 109),(R (R Z5559 u103 103) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3025,(R Z6252 u28 28),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3263,(R Z6603 u44 44),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z4342 u106 106),(R Z7769 u44 44),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),(R Z5277 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z5673 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3495,(R (R Z6947 u24 24) u88 88),(R u72 Z285 72)⟩,⟨Z1304,Z4506,Z1304,Z1304⟩,⟨Z1966,(R Z5392 u103 103),Z1966,Z1966⟩,⟨Z2731,(R (R Z5761 u103 103) u106 106),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z518 12),Z3716,Z7249,(R u12 Z518 12)⟩,⟨Z1457,(R Z4627 u103 103),Z1457,Z1457⟩,⟨(R Z2212 u44 44),(R Z5488 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),Z5866,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z904,(R Z3946 u106 106),(R (R Z7572 u24 24) u88 88),Z904⟩,⟨(R u93 Z1590 93),Z5202,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z5580,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3045,Z6434,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R Z3316 u120 120) 128),(R Z6647 u44 44),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R Z4389 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,(R Z5296 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z5696,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3559,Z7054,(R Z325 u8 8)⟩,⟨Z1348,(R Z4525 u106 106),Z1348,Z1348⟩,⟨Z1993,Z5426,Z1993,Z1993⟩,⟨Z2768,Z5782,Z2768,Z2768⟩⟩,⟨⟨(R Z561 u76 76),Z3763,(R (R Z7335 u24 24) u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R Z4653 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,(R Z5514 u106 106),Z2239,Z2239⟩,⟨Z2968,(R Z6004 u44 44),Z2968,Z2968⟩⟩,⟨⟨Z933,Z4217,(R (R Z7644 u24 24) u88 88),Z933⟩,⟨(R u80 Z1644 80),Z5221,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2421 109),Z5602,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3080,(R (R Z6476 u24 24) u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z141,Z3351,(R (R (R Z6822 u24 24) u44 44) u88 88),Z141⟩,⟨Z1167,Z4436,Z1167,Z1167⟩,⟨Z1867,Z5326,Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z5718 u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3616,Z7131,(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1382 u28 28),Z4548,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u56 Z2044 56),Z5448,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2793 56),Z5806,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3830,Z7491,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),Z4684,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),(R Z5534 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3000,(R Z6074 u44 44),Z3000,Z3000⟩⟩,⟨⟨Z979,Z4248,(R (R (R Z7671 u24 24) u44 44) u88 88),Z979⟩,⟨Z1734,(R Z5239 u103 103),Z1734,Z1734⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z5625 u103 103) u106 106),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3098,(R Z6526 u28 28),Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3141 93) 109),Z6540,(R u1 Z18 1)⟩,⟨Z985,Z4258,(R Z7691 u28 28),Z985⟩,⟨Z1751,Z5245,Z1751,Z1751⟩,⟨(R u49 Z2500 49),(R Z5631 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3372,(R Z6831 u28 28),(R Z164 u8 8)⟩,⟨(R Z1172 u24 24),Z4446,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z1873 45),Z5339,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2645 56),Z5724,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3632,(R Z7153 u44 44),(R u1 Z415 1)⟩,⟨Z1390,Z4556,Z1390,Z1390⟩,⟨(R u72 Z2071 72),Z5455,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2801,(R (R Z5817 u103 103) u106 106),Z2801,Z2801⟩⟩,⟨⟨Z741,Z3852,(R (R Z7502 u24 24) u88 88),Z741⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4691,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2314 109),Z5540,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3007,(R (R Z6122 u24 24) u88 88),Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3209,(R Z6575 u44 44),(R u1 Z36 1)⟩,⟨Z1029,Z4318,Z7735,Z1029⟩,⟨Z1788,Z5263,Z1788,Z1788⟩,⟨(R u113 Z2518 113),(R Z5656 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3456,Z6857,Z244⟩,⟨(R u29 Z1255 29),(R Z4481 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5368,Z1945,Z1945⟩,⟨(R Z2680 u120 120),Z5744,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),Z3675,(R (R Z7233 u24 24) u88 88),(R u14 Z478 14)⟩,⟨Z1411,(R Z4596 u106 106),Z1411,Z1411⟩,⟨(R Z2158 u44 44),Z5475,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z5844 u106 106),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3879,Z7529,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z4730,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),(R Z5565 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3031,(R (R Z6355 u24 24) u88 88),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3297 128),Z6616,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4352,Z7782,(R u93 Z1076 93)⟩,⟨Z1824,Z5283,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R (R Z5680 u103 103) u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3506,(R (R Z6959 u24 24) u88 88),Z300⟩,⟨(R Z1328 u28 28),Z4512,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1972,(R Z5402 u106 106),Z1972,Z1972⟩,⟨Z2742,(R Z5767 u103 103),Z2742,Z2742⟩⟩,⟨⟨Z525,Z3733,(R Z7272 u44 44),Z525⟩,⟨(R Z1465 u76 76),(R Z4639 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2223,Z5497,Z2223,Z2223⟩,⟨Z2949,Z5960,Z2949,Z2949⟩⟩,⟨⟨Z921,Z4194,(R Z7612 u44 44),Z921⟩,⟨(R u93 Z1595 93),Z5209,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),Z5588,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,(R (R Z6454 u24 24) u88 88),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,(R Z6753 u28 28),(R u65 Z115 65)⟩,⟨Z1140,Z4402,Z1140,Z1140⟩,⟨Z1855,Z5302,Z1855,Z1855⟩,⟨(R u49 Z2590 49),Z5705,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3572,Z7085,(R u72 Z334 72)⟩,⟨Z1354,Z4531,Z1354,Z1354⟩,⟨Z2001,Z5434,Z2001,Z2001⟩,⟨Z2779,(R Z5791 u103 103),Z2779,Z2779⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3773,(R Z7345 u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),(R Z4663 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2285,Z5521,Z2285,Z2285⟩,⟨Z2983,Z6024,Z2983,Z2983⟩⟩,⟨⟨Z953,(R Z4226 u106 106),(R (R (R Z7653 u24 24) u44 44) u88 88),Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5608,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3087,(R (R Z6484 u24 24) u88 88),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,Z6546,(R u65 Z22 65)⟩,⟨Z992,Z4272,(R (R Z7705 u28 28) u44 44),Z992⟩,⟨(R Z1760 u106 106),Z5249,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2506 113),Z5638,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3384,(R Z6835 u28 28),(R u72 Z179 72)⟩,⟨Z1187,Z4452,Z1187,Z1187⟩,⟨(R u109 Z1905 109),Z5347,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,(R Z5729 u103 103),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z441 65),Z3639,Z7202,(R u65 Z441 65)⟩,⟨Z1394,(R Z4560 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z5459,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z5822 u103 103) u106 106),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3858,(R (R Z7506 u24 24) u88 88),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4700,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2318 109),Z5546,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3012,(R Z6191 u28 28),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3234 u64 64),Z6580,(R u1 Z40 1)⟩,⟨(R Z1036 u88 88),Z4328,Z7742,(R Z1036 u88 88)⟩,⟨Z1800,Z5268,Z1800,Z1800⟩,⟨(R u49 Z2524 49),Z5661,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3463,(R Z6867 u44 44),(R u14 Z264 14)⟩,⟨Z1278,(R Z4487 u106 106),Z1278,Z1278⟩,⟨Z1956,Z5373,Z1956,Z1956⟩,⟨Z2705,Z5751,Z2705,Z2705⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3689,(R Z7238 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨Z1443,Z4616,Z1443,Z1443⟩,⟨Z2189,Z5480,Z2189,Z2189⟩,⟨(R u49 Z2895 49),(R Z5852 u106 106),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3883,(R Z7549 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5194,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),(R Z5570 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,Z6362,Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3306 128),(R Z6632 u44 44),Z87⟩,⟨(R u93 Z1088 93),Z4368,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1831,(R Z5287 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R Z5685 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z3527,(R Z6994 u44 44),Z317⟩,⟨Z1335,Z4516,Z1335,Z1335⟩,⟨Z1976,Z5409,Z1976,Z1976⟩,⟨(R u56 Z2747 56),(R Z5772 u106 106),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z554,Z3739,(R Z7309 u28 28),Z554⟩,⟨(R u29 Z1472 29),(R Z4644 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2230,Z5502,Z2230,Z2230⟩,⟨Z2958,(R (R Z5984 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z926,Z4206,(R (R (R (R Z7636 u24 24) u28 28) u44 44) u88 88),Z926⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5213,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2395 45),Z5593,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z6462 u24 24) u88 88),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,(R Z6799 u44 44),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z4417,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1859,Z5310,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z5710 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3591,Z7092,(R u72 Z380 72)⟩,⟨Z1358,Z4535,Z1358,Z1358⟩,⟨Z2032,Z5438,Z2032,Z2032⟩,⟨(R Z2783 u120 120),(R Z5796 u106 106),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3799,(R Z7351 u28 28),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1494 93),(R Z4669 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u76 76),Z5526,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2993 u106 106),Z6046,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z960,Z4235,(R (R Z7661 u24 24) u88 88),Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5232,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2470 80),(R Z5617 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3091 128),(R Z6504 u28 28),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3182 u64 64),Z6559,(R u65 Z26 65)⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4282 u103 103),(R (R Z7713 u28 28) u44 44),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z5644,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3433,Z6842,(R u1 Z195 1)⟩,⟨Z1193,Z4463,Z1193,Z1193⟩,⟨Z1924,Z5357,Z1924,Z1924⟩,⟨Z2669,(R Z5733 u106 106),Z2669,Z2669⟩⟩,⟨⟨Z459,Z3645,(R Z7208 u44 44),Z459⟩,⟨Z1401,Z4570,Z1401,Z1401⟩,⟨(R u109 Z2122 109),Z5464,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5829 u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z758 80),Z3866,(R (R Z7510 u24 24) u88 88),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z4705,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z5556,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3019,(R (R Z6246 u24 24) u88 88),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3243 128),Z6594,(R u1 Z44 1)⟩,⟨(R Z1040 u88 88),Z4336,(R Z7749 u44 44),(R Z1040 u88 88)⟩,⟨(R Z1813 u103 103),Z5274,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z5667,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3488,Z6907,(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),Z4495,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5385,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z5758,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3708,(R Z7243 u28 28),(R u12 Z515 12)⟩,⟨Z1450,(R (R Z4624 u103 103) u106 106),Z1450,Z1450⟩,⟨Z2209,(R Z5485 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z5860,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z894,Z3919,(R (R Z7569 u24 24) u88 88),Z894⟩,⟨(R u93 Z1581 93),Z5199,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5576,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3042,(R Z6406 u28 28),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3313 128),(R Z6639 u44 44),(R u1 Z91 1)⟩,⟨Z1105,Z4378,Z1105,Z1105⟩,⟨Z1845,(R Z5292 u106 106),Z1845,Z1845⟩,⟨Z2575,(R Z5691 u106 106),Z2575,Z2575⟩⟩,⟨⟨(R Z321 u8 8),Z3538,(R Z7017 u44 44),(R Z321 u8 8)⟩,⟨Z1344,(R Z4522 u103 103),Z1344,Z1344⟩,⟨Z1986,Z5420,Z1986,Z1986⟩,⟨Z2751,Z5778,Z2751,Z2751⟩⟩,⟨⟨Z558,Z3760,(R (R Z7320 u24 24) u88 88),Z558⟩,⟨(R u29 Z1477 29),(R Z4650 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z5510,Z2236,Z2236⟩,⟨Z2964,Z6000,Z2964,Z2964⟩⟩,⟨⟨Z930,Z4212,(R (R (R Z7640 u24 24) u28 28) u88 88),Z930⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5217,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2409 109),Z5599,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z6470 u24 24) u88 88),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3337,(R (R Z6819 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1160,Z4425,Z1160,Z1160⟩,⟨Z1864,Z5317,Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z5715,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3613,(R (R Z7112 u24 24) u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1375,Z4544,Z1375,Z1375⟩,⟨(R u56 Z2038 56),Z5445,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2789 56),(R Z5801 u106 106),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u14 Z688 14),Z3826,(R Z7378 u44 44),(R u14 Z688 14)⟩,⟨(R u93 Z1498 93),Z4675,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5531,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u106 106),(R Z6058 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z969,Z4245,(R (R (R Z7668 u24 24) u44 44) u88 88),Z969⟩,⟨Z1723,Z5236,Z1723,Z1723⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5622,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3095 128),(R Z6518 u28 28),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3197 128),Z6570,(R u65 Z31 65)⟩,⟨Z1019,Z4294,(R Z7720 u28 28),Z1019⟩,⟨Z1783,Z5259,Z1783,Z1783⟩,⟨(R u113 Z2514 113),Z5652,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3451,(R Z6849 u44 44),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z4468,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z5364,Z1936,Z1936⟩,⟨(R Z2676 u120 120),Z5738,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3654,(R (R Z7229 u24 24) u88 88),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1407,Z4584,Z1407,Z1407⟩,⟨Z2146,Z5471,Z2146,Z2146⟩,⟨(R u56 Z2846 56),(R Z5837 u103 103),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3875,(R Z7516 u28 28),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1553,Z4722,Z1553,Z1553⟩,⟨(R u109 Z2326 109),(R Z5560 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3026,Z6258,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3291 128),(R Z6604 u44 44),(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),(R Z4344 u106 106),Z7770,(R u29 Z1056 29)⟩,⟨Z1818,(R Z5278 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z5674,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3496,(R Z6948 u28 28),(R u72 Z286 72)⟩,⟨Z1307,Z4507,Z1307,Z1307⟩,⟨Z1967,(R Z5396 u103 103),Z1967,Z1967⟩,⟨Z2734,(R Z5762 u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z519 12),Z3718,(R Z7250 u44 44),(R u12 Z519 12)⟩,⟨(R Z1460 u76 76),(R Z4628 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2214 u44 44),(R Z5489 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2939 113),Z5867,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z906,Z3950,(R (R Z7573 u24 24) u88 88),Z906⟩,⟨(R u93 Z1591 93),Z5203,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5584,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3046,Z6442,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,Z6656,(R u1 Z101 1)⟩,⟨Z1127,(R Z4390 u103 103),Z1127,Z1127⟩,⟨Z1849,(R Z5297 u106 106),Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z5697,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3560,(R (R Z7056 u24 24) u88 88),(R u72 Z328 72)⟩,⟨Z1349,(R Z4526 u106 106),Z1349,Z1349⟩,⟨Z1995,Z5428,Z1995,Z1995⟩,⟨Z2769,Z5787,Z2769,Z2769⟩⟩,⟨⟨(R Z562 u76 76),Z3764,(R (R (R Z7336 u24 24) u44 44) u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R Z4654 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,Z5515,Z2240,Z2240⟩,⟨Z2970,Z6008,Z2970,Z2970⟩⟩,⟨⟨Z934,Z4220,(R (R (R Z7645 u24 24) u44 44) u88 88),Z934⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5222,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2424 109),Z5603,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3083 128),(R (R Z6478 u24 24) u88 88),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3352,(R (R Z6823 u24 24) u88 88),(R u12 Z149 12)⟩,⟨Z1168,(R Z4437 u103 103),Z1168,Z1168⟩,⟨Z1868,Z5329,Z1868,Z1868⟩,⟨Z2626,Z5719,Z2626,Z2626⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3617,Z7132,(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1383 u28 28),Z4550,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u56 Z2047 56),Z5449,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2794 56),Z5808,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3842,Z7492,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),Z4686,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),(R Z5535 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3003,Z6078,Z3003,Z3003⟩⟩,⟨⟨Z980,Z4250,(R (R Z7673 u24 24) u88 88),Z980⟩,⟨Z1735,(R Z5240 u106 106),Z1735,Z1735⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5626 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3102,Z6534,Z3102,Z3102⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40266 ok40266)
