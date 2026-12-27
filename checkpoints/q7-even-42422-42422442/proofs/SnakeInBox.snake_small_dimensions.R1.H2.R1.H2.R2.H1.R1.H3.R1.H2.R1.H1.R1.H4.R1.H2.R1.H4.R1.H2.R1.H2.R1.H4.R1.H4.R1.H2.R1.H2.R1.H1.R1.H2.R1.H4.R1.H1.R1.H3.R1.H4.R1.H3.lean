import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s14874 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 891787497707929608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362592311) (lf 139104127590605) (lf 131948912164931)) (node (node (lf 18143619751945) (lf 7674584206371291693076) (lf 18143619751945) (lf 18143619751945)) (lf 100344827939109294114947140) (lf 8389533761) (lf 8265096191712208519192)) (node (node (lf 3825606665) (lf 8560118002699601379364) (lf 3825606665) (lf 3825606665)) (lf 14564384979) (lf 3457359) (lf 7527136372163099492404)) (node (node (lf 1396149973103861810) (lf 9002983993249698086980) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 6510338081) (lf 123156241842222) (lf 7896161332227578953792))) (node (node (node (lf 13221666949) (lf 828737101985349640) (lf 13221666949) (lf 13221666949)) (lf 680003) (lf 16175145169) (lf 1135030262339436640)) (node (node (lf 14564139161) (lf 8560181044298291658772) (lf 14564139161) (lf 14564139161)) (lf 1712209) (lf 3375389) (lf 8264961094718503436332)) (node (node (lf 90673421238059478307651596) (lf 8560118003799113007142) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53332287332377) (lf 3318163) (lf 1080962874132250676)) (node (lf 3825655833) (lf 1925315) (lf 1135006073083625524) (lf 1135023662652096584))) (node (node (node (lf 1712269) (lf 9002902895471056437256) (lf 1712269) (lf 1712269)) (lf 1630402) (lf 139104664461525) (lf 6715425574329711493144)) (node (node (lf 1400995) (lf 107756703318048) (lf 1400995) (lf 1400995)) (lf 14430150867) (lf 3375413) (lf 8265105209906579554348)) (node (node (lf 62125695688749) (lf 1098979471933243440) (lf 62125695688749) (lf 62125695688749)) (lf 761939) (lf 3539325) (lf 8855301946572114755638)) (node (lf 105565532897460) (lf 15369543845) (lf 1008911876090257472) (lf 1008922871206674510))) (node (node (node (lf 99516071190661) (lf 9002758782482003574796) (lf 99516071190661) (lf 99516071190661)) (lf 48933166948361) (lf 860217) (lf 8855301930079440338968)) (node (node (lf 12215181474) (lf 1098997064119549984) (lf 12215181474) (lf 12215181474)) (lf 119311307415701) (lf 3375425) (lf 963875879145439278)) (node (node (lf 93089501971846011145191444) (lf 8560172056890246201400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8389369941) (lf 810742501865848876) (lf 954868679756546112)) (node (lf 4362575925) (lf 59930564993069) (lf 131954482479176) (lf 8254783520)))) (node (node (node (node (lf 1335443) (lf 6789140484234552836104) (lf 1335443) (lf 1335443)) (lf 4362592289) (lf 9298240007368016167084) (lf 1008922871206674499)) (node (node (lf 48929945329673) (lf 9002758786880050085908) (lf 48929945329673) (lf 48929945329673)) (lf 100344827939109294114897932) (lf 3293443) (lf 9298122867041077215256)) (node (node (lf 3154485291) (lf 8560181053094384680996) (lf 3154485291) (lf 3154485291)) (lf 1761479) (lf 3424597) (lf 8265006135112823734324)) (node (node (lf 12416639155) (lf 8560262136579375169606) (lf 12416639155) (lf 12416639155)) (lf 123709890961617) (lf 864790088998453300) (lf 8265105220901695832128))) (node (node (node (lf 10268778629) (lf 1044909887320358920) (lf 10268778629) (lf 10268778629)) (lf 1728707) (lf 2007283) (lf 1135039055815114819)) (node (node (lf 972878684850651272) (lf 747687700647411744) (lf 972878684850651272) (lf 972878684850651272)) (lf 53331750412361) (lf 3490077) (lf 8265006130714777223212)) (node (node (lf 1062952877763674276) (lf 7969885243834116915238) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510288969) (lf 3514795) (lf 9298113875234985246772)) (node (lf 35737953542169) (lf 1089999767986520226) (lf 1135007172595253302) (lf 1135030259721961544))) (node (node (node (lf 1234031381231861779) (lf 9002983960264349253640) (lf 1234031381231861779) (lf 1234031381231861779)) (lf 57729259987013) (lf 1135041812513980628) (lf 8855247886883911794712)) (node (node (lf 99517413499013) (lf 129749620228128) (lf 99517413499013) (lf 99517413499013)) (lf 1744981) (lf 3522869) (lf 9298167914032467279916)) (node (node (lf 4362477613) (lf 1044942872669356080) (lf 4362477613) (lf 4362477613)) (lf 1007699) (lf 864774695835664408) (lf 1080963973643829302)) (node (lf 105565532881048) (lf 7584161865) (lf 1135012670153392192) (lf 1135039055815114830))) (node (node (node (lf 810731505810817156) (lf 9002839847275296391180) (lf 810731505810817156) (lf 810731505810817156)) (lf 57729796874249) (lf 1007723) (lf 1080947480969412632)) (node (node (lf 7046750245) (lf 7969741127546529169444) (lf 7046750245) (lf 7046750245)) (lf 9003002018649834406036) (lf 3375433) (lf 131948912115758)) (node (node (lf 101716973740197) (lf 8560226100085774745656) (lf 101716973740197) (lf 101716973740197)) (lf 1024093) (lf 107213927022636) (lf 1135012667535720512)) (node (lf 499765) (lf 68726792233005) (lf 112155421147203) (lf 8559919828922833928200)))) (node (node (node (node (lf 9463472261) (lf 9002749773083725561864) (lf 9463472261) (lf 9463472261)) (lf 96716463925156082222497824) (lf 1974507) (lf 1135023662652096579)) (node (node (lf 48932092911641) (lf 7969822183543728963604) (lf 48932092911641) (lf 48932092911641)) (lf 8707800064226900869260) (lf 3514795) (lf 1008900880973807660)) (node (node (lf 24741897609229) (lf 9003056033251550101540) (lf 24741897609229) (lf 24741897609229)) (lf 5973401685) (lf 3408215) (lf 1008905279020531764)) (node (node (lf 1515577) (lf 9003056051943247773766) (lf 1515577) (lf 1515577)) (lf 15101296848) (lf 954862087988478004) (lf 9298167925027583557696))) (node (node (node (lf 3020005387) (lf 7305793433487435923464) (lf 3020005387) (lf 3020005387)) (lf 125907840311429) (lf 7852679253) (lf 8264916047727113371672)) (node (node (lf 1279072875734892556) (lf 1044925280483049504) (lf 1279072875734892556) (lf 1279072875734892556)) (lf 62128917192781) (lf 3457325) (lf 1080958476085690412)) (node (node (lf 1062952877763625100) (lf 9002947947960004640806) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 119311441764505) (lf 3391859) (lf 8855446060660679245876)) (node (lf 3825639449) (lf 16443580645) (lf 918841539252813888) (lf 8265096220299510841420))) (node (node (node (lf 1220629) (lf 76969035431948) (lf 1220629) (lf 1220629)) (lf 44535120453641) (lf 1135041811574325428) (lf 8264961083723387158552)) (node (node (lf 1026919682631049378) (lf 972878680487821344) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 102762974726248130400632852) (lf 3473719) (lf 1080962874132037678)) (node (node (lf 12282405043) (lf 1044943972181000240) (lf 12282405043) (lf 12282405043)) (lf 1728715) (lf 954846689523949592) (lf 1008906378532208694)) (node (lf 1007667) (lf 16108036324) (lf 112163272884296) (lf 9298167936022699835476))) (node (node (node (lf 1253523) (lf 8707908114877520871436) (lf 1253523) (lf 1253523)) (lf 1663051) (lf 139104597410012) (lf 7896125281440327368728)) (node (node (lf 3825524745) (lf 882795691481890852) (lf 3825524745) (lf 3825524745)) (lf 1761367) (lf 3391821) (lf 123151745400878)) (node (node (lf 9002857885867424759972) (lf 8560181070686570725444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832804045) (lf 1008900880973979692) (lf 8265060184905422045248)) (node (lf 1024061) (lf 139104127639757) (lf 1008918479804039244) (lf 6789068426640514777096)))) (node (node (node (node (lf 10000375941) (lf 7305658325498614562824) (lf 10000375941) (lf 10000375941)) (lf 1581240) (lf 7584194609) (lf 1135024764781297750)) (node (node (lf 10268876937) (lf 7305793440084505690132) (lf 10268876937) (lf 10268876937)) (lf 12322848423588720623686) (lf 3424531) (lf 8855247897879028072492)) (node (node (lf 59926672416781) (lf 972868784883105830) (lf 59926672416781) (lf 59926672416781)) (lf 5973401673) (lf 3359067) (lf 8265060178308352278580)) (node (lf 3825655861) (lf 1990885) (lf 1008905279020490804) (lf 131948912164936))) (node (node (node (lf 13758472325) (lf 9002893888271801679880) (lf 13758472325) (lf 13758472325)) (lf 1026932878448541828) (lf 68727329169461) (lf 918817891967942680)) (node (node (lf 6510092321) (lf 891803990382395424) (lf 6510092321) (lf 6510092321)) (lf 16175079633) (lf 3440943) (lf 1008900880974069804)) (node (node (lf 1360121175547961382) (lf 882806686598234160) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 119311374647448) (lf 3416479) (lf 7527136373262611120182)) (node (lf 106115288719541) (lf 15906676933) (lf 954868679756505152) (lf 9298122895628379537484))) (node (node (node (lf 46732801155093) (lf 8560027917512914272268) (lf 46732801155093) (lf 46732801155093)) (lf 48933703852101) (lf 16242098358) (lf 864774696573861912)) (node (node (lf 3691372583) (lf 1044942872669356064) (lf 3691372583) (lf 3691372583)) (lf 134704738771155) (lf 3391803) (lf 1008906378532012078)) (node (node (lf 1482805) (lf 1062968266563715120) (lf 1482805) (lf 1482805)) (lf 6510321741) (lf 1080953530968047640) (lf 9298167919530025418806)) (node (lf 1548459) (lf 15906726059) (lf 117653516124227) (lf 9298239994716249522262))) (node (node (node (lf 1761427) (lf 972858889278324756) (lf 1761427) (lf 1761427)) (lf 1679437) (lf 1139544861982818492) (lf 954846689524039704)) (node (node (lf 3288637449) (lf 1044925280483147812) (lf 3288637449) (lf 3288637449)) (lf 1540279456911474758) (lf 3539277) (lf 1135039055815114798)) (node (node (lf 9002857885867424645268) (lf 8560226106682844512324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338135) (lf 1080971124496269356) (lf 963875879145553984)) (node (lf 12685058221) (lf 132507057823917) (lf 116553870327875) (lf 747672307484590088))))) (node (node (node (node (node (lf 1204357) (lf 972852292208558088) (lf 1204357) (lf 1204357)) (lf 4362592303) (lf 139104127590573) (lf 138546787237955)) (node (node (lf 31338296188949) (lf 9002749779680795328532) (lf 31338296188949) (lf 31338296188949)) (lf 100344237589254090412032012) (lf 925793) (lf 8855392002071987912728)) (node (node (lf 7046897713) (lf 8707691955289546227748) (lf 7046897713) (lf 7046897713)) (lf 14564384967) (lf 3539279) (lf 864790089736650804)) (node (node (lf 1396146674501828646) (lf 8707908145663846449220) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 6510288929) (lf 123151745310766) (lf 8265096213702441074752))) (node (node (node (lf 13221798021) (lf 882780298319101960) (lf 13221798021) (lf 13221798021)) (lf 1614019) (lf 132507057856721) (lf 1135030259721961539)) (node (node (lf 101715094446217) (lf 8560226080294565445652) (lf 101715094446217) (lf 101715094446217)) (lf 44535523156041) (lf 3391773) (lf 7527136367765052981292)) (node (node (lf 95119232770189) (lf 9002839861568947552294) (lf 95119232770189) (lf 95119232770189)) (lf 5973385289) (lf 3375457) (lf 1135006070466002996)) (node (lf 466999) (lf 1925283) (lf 954863182198366262) (lf 1008923970718318664))) (node (node (node (lf 1712265) (lf 7969930263337716285448) (lf 1712265) (lf 1712265)) (lf 14362927298) (lf 139104664461493) (lf 7084360455804573614104)) (node (node (lf 1466531) (lf 108856349163552) (lf 1466531) (lf 1466531)) (lf 16309199059) (lf 3391797) (lf 8855401020266358947884)) (node (node (lf 4362477615) (lf 891820483057057840) (lf 4362477615) (lf 4362477615)) (lf 761931) (lf 3383707) (lf 9298023804341949300790)) (node (lf 864792845495992472) (lf 1908841) (lf 1008913531800387648) (lf 1080980466318344270))) (node (node (node (lf 117108257235077) (lf 972854491231944716) (lf 117108257235077) (lf 117108257235077)) (lf 57729259970569) (lf 1693417238545760312) (lf 9298023787849274884120)) (node (node (lf 3288653861) (lf 747687701318516772) (lf 3288653861) (lf 3288653861)) (lf 121510330671253) (lf 3408193) (lf 1008911876090232878)) (node (node (lf 93091568025198314593337380) (lf 7674737348549831868472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 761941) (lf 864785697394393132) (lf 963875879145504832)) (node (lf 4362575917) (lf 68727060930637) (lf 138549404860488) (lf 91267719888934)))) (node (node (node (node (lf 1597587) (lf 7674584199774221926408) (lf 1597587) (lf 1597587)) (lf 4362543153) (lf 8855504637150434525356) (lf 1008922877850550356)) (node (node (lf 48932092846101) (lf 1044916484390125588) (lf 48932092846101) (lf 48932092846101)) (lf 112713566560397) (lf 3326211) (lf 8855446045267516456984)) (node (node (lf 15772000427) (lf 8560262117887677497380) (lf 15772000427) (lf 15772000427)) (lf 1777753) (lf 3473749) (lf 8855301945472603127860)) (node (node (lf 12416639143) (lf 8707836089169320017990) (lf 12416639143) (lf 12416639143)) (lf 123709823844560) (lf 98966985834548) (lf 8855401031261475225664))) (node (node (node (lf 10201669764) (lf 1098953083654111240) (lf 10201669764) (lf 10201669764)) (lf 46734412161093) (lf 1990867) (lf 7084324427007554584600)) (node (node (lf 2214764557) (lf 90163174998048) (lf 2214764557) (lf 2214764557)) (lf 62127843434569) (lf 3522845) (lf 8855301941074556616748)) (node (node (lf 1062944631225090188) (lf 8560181054193896308774) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288921) (lf 3309923) (lf 8265105214304626065460)) (node (lf 4362543157) (lf 1876069) (lf 105557948653632) (lf 1135039055815114824))) (node (node (node (lf 1220755) (lf 8707908112678497615880) (lf 1220755) (lf 1220755)) (lf 40136939708425) (lf 1135041812513980596) (lf 9297969744653746339864)) (node (node (lf 125906229502117) (lf 134148203610144) (lf 125906229502117) (lf 125906229502117)) (lf 46734814781461) (lf 3359031) (lf 9298239971626505338924)) (node (node (lf 7583703085) (lf 1062957271447273520) (lf 7583703085) (lf 7583703085)) (lf 12765696389844770111562) (lf 878307490654584856) (lf 1135007169977581622)) (node (lf 516147) (lf 860233) (lf 1135012667535679552) (lf 8265105231896812109908))) (node (node (node (lf 954846693886673028) (lf 8560172032700990390284) (lf 954846693886673028) (lf 954846693886673028)) (lf 57730333745161) (lf 2072701) (lf 1134990677303164952)) (node (node (lf 3825606695) (lf 8560036937906308562980) (lf 3825606695) (lf 3825606695)) (lf 9002984002601856041108) (lf 3424585) (lf 138546787188782)) (node (node (lf 134702322573477) (lf 8707908139066776682552) (lf 134702322573477) (lf 134702322573477)) (lf 15101305045) (lf 918828892922937388) (lf 918839882334961728)) (node (lf 8389107765) (lf 139104396091627) (lf 112163272900684) (lf 666607513789169672)))) (node (node (node (node (lf 10000343173) (lf 747672308155727880) (lf 10000343173) (lf 10000343173)) (lf 12953551032) (lf 1966314) (lf 1008923970718318659)) (node (node (lf 48932092846089) (lf 8560117993903508357140) (lf 48932092846089) (lf 48932092846089)) (lf 8707854109071898132620) (lf 3547567) (lf 7084360466799689891884)) (node (node (lf 59926403964941) (lf 828753594659766310) (lf 59926403964941) (lf 59926403964941)) (lf 48934106603545) (lf 3424599) (lf 1080962874132201524)) (node (node (lf 35737953558581) (lf 8560262142076933308496) (lf 35737953558581) (lf 35737953558581)) (lf 15101264080) (lf 954862082686738484) (lf 9298239982621621616704))) (node (node (node (lf 3020005381) (lf 7674728314962298044424) (lf 3020005381) (lf 3020005381)) (lf 125908377182341) (lf 8389566549) (lf 8855211858086892765208)) (node (node (lf 1279072875734794252) (lf 1062939679260966944) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 132506252353741) (lf 3506477) (lf 1135001672419442732)) (node (node (lf 11142112670088899674150) (lf 8560262118987189125158) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 123709622509721) (lf 3408249) (lf 9298167918430513791028)) (node (lf 532537) (lf 15638241477) (lf 105558351306816) (lf 8855392030659290234956))) (node (node (node (lf 5704425491) (lf 1062926485121400844) (lf 5704425491) (lf 5704425491)) (lf 57730333745223) (lf 1990871) (lf 9297978751853001097240)) (node (node (lf 1026915284114751620) (lf 1044936275599491104) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 102762974726246480931749908) (lf 3506487) (lf 1135006070465789998)) (node (node (lf 12148170899) (lf 1062958370958917680) (lf 12148170899) (lf 12148170899)) (lf 14765670602) (lf 963853888912908312) (lf 8265096208204882935862)) (node (lf 1007659) (lf 1908964) (lf 5235081283) (lf 9298239993616737894484))) (node (node (node (lf 1499289) (lf 738671705165398036) (lf 1499289) (lf 1499289)) (lf 5302231115) (lf 139104597409980) (lf 8265060162915189489688)) (node (node (lf 7046897703) (lf 891802890870849572) (lf 7046897703) (lf 7046897703)) (lf 12617996333166656897094) (lf 3440973) (lf 1008922871206674478)) (node (node (lf 9002857885867424759956) (lf 8707755023276515573828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353237) (lf 1008913530458210348) (lf 8855355995265201438784)) (node (lf 12953559221) (lf 139104127639725) (lf 1080976068271767619) (lf 7969660047360073564168)))) (node (node (node (node (lf 11074117765) (lf 7969741112153366380552) (lf 11074117765) (lf 11074117765)) (lf 565315) (lf 7584161841) (lf 1135024762163740739)) (node (node (lf 12416393365) (lf 7674728321559367811092) (lf 12416393365) (lf 12416393365)) (lf 1504246261309063238) (lf 3375385) (lf 9297969755648862617644)) (node (node (lf 59926403915789) (lf 1044926379994775590) (lf 59926403915789) (lf 59926403915789)) (lf 48934106505241) (lf 3391835) (lf 8855355988668131672116)) (node (lf 4362543159) (lf 1876163) (lf 1008913530995081268) (lf 138546787237960))) (node (node (node (lf 13758734477) (lf 7674737322161552801800) (lf 13758734477) (lf 13758734477)) (lf 1026937276495052932) (lf 139104664576213) (lf 1008889885857529880)) (node (node (lf 319523) (lf 1044926379994693664) (lf 319523) (lf 319523)) (lf 1728595) (lf 3457327) (lf 1080958476085739564)) (node (node (lf 1360121175480811558) (lf 891813885987192880) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 123159866687640) (lf 3441021) (lf 864791189248278582)) (node (lf 106115288719513) (lf 15906676901) (lf 954870336271843392) (lf 8855446073854818779212))) (node (node (node (lf 5704687637) (lf 9002749775282748817420) (lf 5704687637) (lf 5704687637)) (lf 57729796874309) (lf 958569) (lf 7822284261949826400280)) (node (node (lf 30239724199943) (lf 936857579513495584) (lf 30239724199943) (lf 30239724199943)) (lf 117112149942421) (lf 3440955) (lf 918839882200645678)) (node (node (lf 64324987412517) (lf 1062977062656868400) (lf 64324987412517) (lf 64324987412517)) (lf 8389402717) (lf 1080947480969371672) (lf 9298239977124063477814)) (node (lf 1466539) (lf 1925323) (lf 117660831105096) (lf 9298240000213807661152))) (node (node (node (lf 1761463) (lf 1044916484389994516) (lf 1761463) (lf 1761463)) (lf 44535388921925) (lf 1024113) (lf 1008889885857792024)) (node (node (lf 7046832165) (lf 1062939679261065252) (lf 7046832165) (lf 7046832165)) (lf 1540282755513507910) (lf 3359055) (lf 7084369478396991160372)) (node (node (lf 1499191) (lf 9002947964452679057476) (lf 1499191) (lf 1499191)) (lf 6510338127) (lf 1135001675037114412) (lf 1008911876090347584)) (node (lf 16980091061) (lf 139104396091597) (lf 117653516173379) (lf 74770012176392))))) (node (node (node (node (node (lf 1335429) (lf 1044909887320227848) (lf 1335429) (lf 1335429)) (lf 4228309039) (lf 139104127393965) (lf 138551552344142)) (node (node (lf 48930482233365) (lf 747678905225494548) (lf 48930482233365) (lf 48930482233365)) (lf 100344827885064449117683724) (lf 925761) (lf 9298113859841822457880)) (node (node (lf 7046832137) (lf 7305793448880598712356) (lf 7046832137) (lf 7046832137)) (lf 1777879) (lf 3375445) (lf 7822284277342989189172)) (node (node (lf 1396149973103861798) (lf 7969930297422576746566) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6510223393) (lf 123158389325870) (lf 8855392024062220468288))) (node (node (node (lf 7231862348606289805445) (lf 891787497708060680) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1630403) (lf 132506990739664) (lf 1135030264486920288)) (node (node (lf 119309428007061) (lf 9002983966861419020308) (lf 119309428007061) (lf 119309428007061)) (lf 53331750412365) (lf 3440925) (lf 7822284272944942678060)) (node (node (lf 130303739125925) (lf 8560172046994641551398) (lf 130303739125925) (lf 130303739125925)) (lf 48933972287513) (lf 3408225) (lf 8265096207105371308084)) (node (lf 3825655833) (lf 1990851) (lf 1008906378532118582) (lf 1080981565829988424))) (node (node (node (lf 14026907785) (lf 8560226073697495678984) (lf 14026907785) (lf 14026907785)) (lf 44535120453701) (lf 139104664330421) (lf 810731500642664472)) (node (node (lf 1351717) (lf 114354578391072) (lf 1351717) (lf 1351717)) (lf 14295916691) (lf 3424565) (lf 9298122878036193493036)) (node (node (lf 7583703087) (lf 936856480001851440) (lf 7583703087) (lf 7583703087)) (lf 1007709) (lf 810737553325326360) (lf 918834384642572342)) (node (lf 101717040857240) (lf 7584161865) (lf 1080969474624847936) (lf 1080981565829988430))) (node (node (node (lf 117110136316053) (lf 1098955282677366796) (lf 117110136316053) (lf 117110136316053)) (lf 57730333810761) (lf 1024123) (lf 954846689523990552)) (node (node (lf 3825524773) (lf 6789149506826970382372) (lf 3825524773) (lf 3825524773)) (lf 9003002018649834406084) (lf 3440961) (lf 1135012667535654958)) (node (node (lf 93091568025198314593337364) (lf 8560181064089500958776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389369933) (lf 864785690951942188) (lf 1008911876090298432)) (node (lf 532541) (lf 68727060930605) (lf 138546787188803) (lf 972885279906660420)))) (node (node (node (node (lf 106663500726404) (lf 7969732104954111623176) (lf 106663500726404) (lf 106663500726404)) (lf 4362543137) (lf 9298240007368015970476) (lf 1080980466318344259)) (node (node (lf 31338296188937) (lf 1098959680723877908) (lf 31338296188937) (lf 31338296188937)) (lf 121509793800333) (lf 3449251) (lf 9298167903037351002136)) (node (node (lf 128654404575394) (lf 8707836070477622345764) (lf 128654404575394) (lf 128654404575394)) (lf 53332287348821) (lf 3539285) (lf 9298023803242437673012)) (node (node (lf 1515703) (lf 9002983994349209714758) (lf 1515703) (lf 1515703)) (lf 123709823844560) (lf 107214463893556) (lf 9298122889031309770816))) (node (node (node (lf 1197998185629450251) (lf 7969822176946659196936) (lf 1197998185629450251) (lf 1197998185629450251)) (lf 125908377247941) (lf 1990835) (lf 7527046284777389129752)) (node (node (lf 1279055281669701644) (lf 936838887815544864) (lf 1279055281669701644) (lf 1279055281669701644)) (lf 62128917192783) (lf 3375405) (lf 9298023798844391161900)) (node (node (lf 1062952877763674252) (lf 8707755006783841157158) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973286937) (lf 3342691) (lf 8855401024664405458996)) (node (lf 3825639449) (lf 7852564517) (lf 107215269199936) (lf 1008918473160114252))) (node (node (node (lf 1466515) (lf 7231790286609372577804) (lf 1466515) (lf 1466515)) (lf 48933703852103) (lf 1135041812513849524) (lf 7084369463003828371480)) (node (node (lf 125905692565637) (lf 882806686598234144) (lf 125905692565637) (lf 125905692565637)) (lf 102762974726248130400632900) (lf 3408183) (lf 864790088797028398)) (node (node (lf 1466419) (lf 936857579513495600) (lf 1466419) (lf 1466419)) (lf 1810643) (lf 107212584845336) (lf 8265060179407863906358)) (node (lf 516139) (lf 16108036324) (lf 1135014321366990912) (lf 9298122900026426048596))) (node (node (node (lf 954862087250813074) (lf 7969885229540465754124) (lf 954862087250813074) (lf 954862087250813074)) (lf 99135754527527676485877828) (lf 8389566573) (lf 918817892102406168)) (node (node (lf 3288653833) (lf 9002758795676143108132) (lf 3288653833) (lf 3288653833)) (lf 9003002017000365523092) (lf 3457353) (lf 1008918473160097838)) (node (node (lf 103916265447589) (lf 7674737355146901635140) (lf 103916265447589) (lf 103916265447589)) (lf 15101305037) (lf 94563235029036) (lf 7822338327135587500096)) (node (lf 499757) (lf 132507057873101) (lf 963882476215304259) (lf 6051198663690790535176)))) (node (node (node (node (lf 11074084997) (lf 6789149491433807593480) (lf 11074084997) (lf 11074084997)) (lf 12953551032) (lf 1974385) (lf 1008923977362178134)) (node (node (lf 10330573028833030774804) (lf 8707691946493453205524) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 8707854109071898083468) (lf 3383707) (lf 7527082324569524437036)) (node (node (lf 26941055082509) (lf 882796790993518630) (lf 26941055082509) (lf 26941055082509)) (lf 6510288983) (lf 3473751) (lf 1135006070465953844)) (node (node (lf 3825655861) (lf 8707908156658962727000) (lf 3825655861) (lf 3825655861)) (lf 106994141370981130044981282) (lf 963869282075697204) (lf 1080976068271767624))) (node (node (node (lf 5167751181) (lf 7969876220142187741192) (lf 5167751181) (lf 5167751181)) (lf 1026937276964839618) (lf 8389566517) (lf 9297933715856727310360)) (node (node (lf 4362346521) (lf 1098968476816801824) (lf 4362346521) (lf 4362346521)) (lf 15101206733) (lf 3359023) (lf 8265060173910305767468)) (node (node (lf 1360113478899417126) (lf 8707908129171172032550) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 123709622493337) (lf 3424633) (lf 9298239976024551850036)) (node (lf 4362543129) (lf 15638241445) (lf 107215269249088) (lf 8265105227498765598796))) (node (node (node (lf 3556974613) (lf 7674584201973245181964) (lf 3556974613) (lf 3556974613)) (lf 48933166964745) (lf 1990839) (lf 864774696171208728)) (node (node (lf 1026919682161262724) (lf 891820483057057824) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 102762974726248130400518164) (lf 3522871) (lf 864791188308672558)) (node (node (lf 16308936883) (lf 1044949469739221040) (lf 16308936883) (lf 16308936883)) (lf 1810525) (lf 1008889885857701912) (lf 8265105215404137693238)) (node (lf 11585104751533025017898) (lf 1966313) (lf 116553870278723) (lf 8855446079352376918102))) (node (node (node (lf 1761433) (lf 81367081943060) (lf 1761433) (lf 1761433)) (lf 15772262603) (lf 139104597278908) (lf 8855355973274968883224)) (node (node (lf 7046750217) (lf 936838887815643172) (lf 7046750217) (lf 7046750217)) (lf 12617996333166656897094) (lf 3457357) (lf 1080987063388209198)) (node (node (lf 9002839869819446395028) (lf 9002902928456405270596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16980353229) (lf 1080958479508570156) (lf 9298077853035035983936)) (node (lf 12953559213) (lf 139104396091621) (lf 1135019267223158860) (lf 8559955857719852957704)))) (node (node (node (node (lf 13221601413) (lf 8560036922513145774088) (lf 13221601413) (lf 13221601413)) (lf 581699) (lf 16175177961) (lf 1080987066810892384)) (node (node (lf 12416393353) (lf 8560172037099036901396) (lf 12416393353) (lf 12416393353)) (lf 1504253957957607498) (lf 3424537) (lf 7084369473998944649260)) (node (node (lf 90671650296583557193433100) (lf 1098969576328527910) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 5973401625) (lf 3440987) (lf 9298077846437966217268)) (node (lf 35737953558553) (lf 1876131) (lf 1080962877555081268) (lf 1008922871206674504))) (node (node (node (lf 112161729912964) (lf 7969885227341442498568) (lf 112161729912964) (lf 112161729912964)) (lf 47834058006599) (lf 139104664576181) (lf 1080947480969199640)) (node (node (lf 1351843) (lf 1098969576328445984) (lf 1351843) (lf 1351843)) (lf 5839167571) (lf 3506479) (lf 8265096202707324796972)) (node (node (lf 3288719405) (lf 1044936275599491120) (lf 3288719405) (lf 3288719405)) (lf 123159866671256) (lf 3473789) (lf 7822284278442500816950)) (node (lf 106115288703129) (lf 16443547845) (lf 963875879145463872) (lf 9298167931624653324364))) (node (node (node (lf 99516071190675) (lf 747674507178983436) (lf 99516071190675) (lf 99516071190675)) (lf 44535120437257) (lf 958553) (lf 7896071238244798824472)) (node (node (lf 56628540203047) (lf 1044943972181000224) (lf 56628540203047) (lf 56628540203047)) (lf 134705007239381) (lf 3473723) (lf 105558351282222)) (node (node (lf 31339638464533) (lf 7305793459875714990136) (lf 31339638464533) (lf 31339638464533)) (lf 794717) (lf 1134996726496591896) (lf 918839882200711232)) (node (lf 12617924778) (lf 1925291) (lf 123158389325896) (lf 828743703551475732))) (node (node (node (lf 117659959230610) (lf 6125057704176870785044) (lf 117659959230610) (lf 117659959230610)) (lf 59928820162573) (lf 1024097) (lf 1134990677303214104)) (node (node (lf 7046897701) (lf 1098968476816900132) (lf 7046897701) (lf 7046897701)) (lf 1540282755446358086) (lf 3408207) (lf 7527091336166825705524)) (node (node (lf 11437260579666835947558) (lf 8560262135479863541828) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376054863) (lf 98966985670702) (lf 1080969471202017344)) (node (lf 16980091053) (lf 139104396091565) (lf 123151745400899) (lf 828737101985218568))))) (node (node (node (node (node (lf 1597573) (lf 738665108900970504) (lf 1597573) (lf 1597573)) (lf 1581121) (lf 9298240007368016167116) (lf 963886874261880899)) (node (node (lf 31337759285257) (lf 7305658332095684329492) (lf 31337759285257) (lf 31337759285257)) (lf 100344827939109294114947084) (lf 794689) (lf 8265105198911463276568)) (node (node (lf 7046897673) (lf 8560172045895129923620) (lf 7046897673) (lf 7046897673)) (lf 1761491) (lf 3391829) (lf 7896071253637961613364)) (node (node (lf 1396149973036711974) (lf 8560226107782356140102) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 106389051217826615441096736) (lf 138549404860462) (lf 9298113881832055013440))) (node (node (node (lf 4899151881) (lf 972852292208689160) (lf 4899151881) (lf 4899151881)) (lf 1663171) (lf 13651140117478999998514) (lf 1135039058432458864)) (node (node (lf 119309428007049) (lf 9003056024455457079316) (lf 119309428007049) (lf 119309428007049)) (lf 62127843434573) (lf 3473693) (lf 7896071249239915102252)) (node (node (lf 846771849111306380) (lf 8707745999584586399782) (lf 846771849111306380) (lf 846771849111306380)) (lf 5973385241) (lf 3473761) (lf 8855392017465150701620)) (node (lf 4362543157) (lf 1990819) (lf 1008913531129298998) (lf 1135024762163740744))) (node (node (node (lf 13959790728) (lf 8560262102494514708488) (lf 13959790728) (lf 13959790728)) (lf 48933166964805) (lf 134705544077493) (lf 8264952076524132401176)) (node (node (lf 3557138469) (lf 127550328537120) (lf 3557138469) (lf 3557138469)) (lf 8929188018558074372242) (lf 3506485) (lf 8855446056262632734764)) (node (node (lf 62126769446959) (lf 972885277557686320) (lf 62126769446959) (lf 62126769446959)) (lf 778323) (lf 864774695634100248) (lf 1008906378532159542)) (node (lf 105565532897432) (lf 925801) (lf 1080969471201927232) (lf 1135024762163740750))) (node (node (node (lf 117110136283269) (lf 8560117989505461846028) (lf 117110136283269) (lf 117110136283269)) (lf 48933703852041) (lf 1007731) (lf 1008889885857742872)) (node (node (lf 2617548809) (lf 7674593222366639472676) (lf 2617548809) (lf 2617548809)) (lf 8117540287063797563540) (lf 3547567) (lf 123151745351726)) (node (node (lf 93091568025198314593222676) (lf 9002902921859335503928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 761933) (lf 94568939323436) (lf 1080969471201968192)) (node (lf 4094074925) (lf 62129722466349) (lf 138551552344136) (lf 1044942873944719428)))) (node (node (node (node (lf 1089541) (lf 8560027915313891016712) (lf 1089541) (lf 1089541)) (lf 4362477601) (lf 9298240007367613317292) (lf 1135023665269669972)) (node (node (lf 48930482233353) (lf 7674674278363839266836) (lf 48930482233353) (lf 48930482233353)) (lf 8707854109071898132676) (lf 3482023) (lf 9298239960631389061144)) (node (node (lf 1417261) (lf 8707908128071660404772) (lf 1417261) (lf 1417261)) (lf 48934106603593) (lf 3359063) (lf 954862082686779444)) (node (node (lf 1499315) (lf 8707908146763358076998) (lf 1499315) (lf 1499315)) (lf 15101296856) (lf 98961281540148) (lf 8855446067257749012544))) (node (node (node (lf 1155085) (lf 8560117987306438590472) (lf 1155085) (lf 1155085)) (lf 117111747289221) (lf 2007157) (lf 774702704026288152)) (node (node (lf 1279072875734892564) (lf 972867685371379744) (lf 1279072875734892564) (lf 1279072875734892564)) (lf 53331750395977) (lf 3391789) (lf 1008900880974020652)) (node (node (lf 8707709974640019669132) (lf 8560226090190170095654) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123709622509781) (lf 3482023) (lf 9298122882434240004148)) (node (lf 466997) (lf 15906709733) (lf 918839882200670272) (lf 1080976068271784012))) (node (node (node (lf 1728659) (lf 738667307118886924) (lf 1728659) (lf 1728659)) (lf 57729796874311) (lf 1103514964915290292) (lf 819738699897421848)) (node (node (lf 810742502000967812) (lf 891813885987192864) (lf 810742502000967812) (lf 810742502000967812)) (lf 102762089264516544363790356) (lf 3424567) (lf 1008905279020367918)) (node (node (lf 3691421747) (lf 972886377069330480) (lf 3691421747) (lf 3691421747)) (lf 1810635) (lf 83568118751256) (lf 8855355989767643299894)) (node (lf 417835) (lf 16108036324) (lf 112155286896707) (lf 8855446078252865290324))) (node (node (node (lf 954862087250813060) (lf 8707836057283482812428) (lf 954862087250813060) (lf 954862087250813060)) (lf 99135754527527676485877768) (lf 114852565098911132447113276) (lf 7822338305145354944536)) (node (node (lf 7046832167) (lf 828752495148138532) (lf 7046832167) (lf 7046832167)) (lf 9003002018649834291348) (lf 3375437) (lf 1080976068271767598)) (node (node (lf 6936804533563976614036) (lf 7969885260326791331908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980386013) (lf 1008900885470511148) (lf 7896125303430559924288)) (node (lf 8389107757) (lf 132507057873069) (lf 1008918477656555596) (lf 6124985639985762959368)))) (node (node (node (node (lf 13221568645) (lf 7231871349203642138632) (lf 13221568645) (lf 13221568645)) (lf 1581244) (lf 7584194665) (lf 1080981565829988419)) (node (node (lf 10330573028832560971784) (lf 9002839851673342902292) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12322848423588720623686) (lf 3391755) (lf 8264952087519248678956)) (node (node (lf 59926672416805) (lf 936839987327270950) (lf 59926672416805) (lf 59926672416805)) (lf 53332287348761) (lf 3490135) (lf 7822338320538517733428)) (node (node (lf 31339772813337) (lf 9003056061838852423768) (lf 31339772813337) (lf 31339772813337)) (lf 1925349) (lf 1008905283517022260) (lf 1135019264605519944))) (node (node (node (lf 11610988677) (lf 8560172030501967134728) (lf 11610988677) (lf 11610988677)) (lf 954875284410613892) (lf 7852433461) (lf 864774695634190360)) (node (node (lf 6509830169) (lf 91262686642208) (lf 6509830169) (lf 6509830169)) (lf 16174948557) (lf 3408175) (lf 8855355984270085161004)) (node (node (lf 1360121175547961386) (lf 9003056034351061729318) (lf 1360121175547961386) (lf 1360121175547961386)) (lf 1008925627905638552) (lf 3449251) (lf 864791188845625398)) (node (lf 466969) (lf 16443613413) (lf 954868685058244672) (lf 8855401037858544992332))) (node (node (node (lf 5704458261) (lf 7969732107153134878732) (lf 5704458261) (lf 5704458261)) (lf 57729259986953) (lf 1761463) (lf 7527136356769936703512)) (node (node (lf 8412526040113556504708) (lf 936856480001851424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 119311307530437) (lf 3359035) (lf 100060390408238)) (node (node (lf 8929043885775664726162) (lf 1044953867785797680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510321749) (lf 1008913529116033048) (lf 8855446061760190873654)) (node (lf 1548467) (lf 1941739) (lf 116561319460936) (lf 9298167937122211463254))) (node (node (node (lf 1499283) (lf 828743699054985236) (lf 1499283) (lf 1499283)) (lf 128656552321218) (lf 139104060407996) (lf 9298077831044803428376)) (node (node (lf 3825606693) (lf 972867685371478052) (lf 3825606693) (lf 3825606693)) (lf 1540282755513507922) (lf 3490125) (lf 1135030259721961518)) (node (node (lf 9002857884217955877012) (lf 7969930296323065118788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1135030266232471756) (lf 1080958476085649452) (lf 954868679756595264)) (node (lf 16980123837) (lf 132507057823949) (lf 1135019264605519939) (lf 738665108095631368)))) (node (node (node (node (lf 11074183301) (lf 9002758780282980319240) (lf 11074183301) (lf 11074183301)) (lf 614467) (lf 16175177937) (lf 1080987068958376032)) (node (node (lf 14563877001) (lf 7674737328758622568468) (lf 14563877001) (lf 14563877001)) (lf 1504253957890457670) (lf 3490073) (lf 819749695013699628)) (node (node (lf 90673421238059478307651620) (lf 7969822193439333613606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6510288981) (lf 3473755) (lf 1008905279020580916)) (node (lf 4362543159) (lf 1990891) (lf 1080962874132160564) (lf 1080980466318344264))) (node (node (node (lf 1155209) (lf 8560181037701221892104) (lf 1155209) (lf 1155209)) (lf 14362927298) (lf 134706483601589) (lf 1134990677302951960)) (node (node (lf 1368227) (lf 101158828245024) (lf 1368227) (lf 1368227)) (lf 7718215763) (lf 3522863) (lf 8855392013067104190508)) (node (node (lf 35737416622125) (lf 1062950674377408560) (lf 35737416622125) (lf 35737416622125)) (lf 778333) (lf 3506557) (lf 8265006136212335362102)) (node (lf 864792845495992472) (lf 16443547813) (lf 1008911880586788928) (lf 9298239989218691383372))) (node (node (node (lf 117108257235091) (lf 7305658327697637818380) (lf 117108257235091) (lf 117108257235091)) (lf 57730333745221) (lf 7852597337) (lf 8265006119719660945432)) (node (node (lf 1368226) (lf 1044949469739221024) (lf 1368226) (lf 1368226)) (lf 134704738771141) (lf 3350935) (lf 954868679756480558)) (node (node (lf 64324987297813) (lf 7674728341350577111096) (lf 64324987297813) (lf 64324987297813)) (lf 6241820749) (lf 1134990677303123992) (lf 105558351347776)) (node (lf 1548349) (lf 1941613) (lf 131948912115779) (lf 882786899080019988))) (node (node (node (lf 1253401) (lf 738671705970737172) (lf 1253401) (lf 1253401)) (lf 59928551661581) (lf 1024065) (lf 7896161310237346398232)) (node (node (lf 7046733833) (lf 7674674287159932289060) (lf 7046733833) (lf 7046733833)) (lf 14564384979) (lf 3440975) (lf 8264961099116549947444)) (node (node (lf 11437260579666835947558) (lf 8707836088069808390212) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1843297) (lf 105564055535662) (lf 1135012667535769664)) (node (lf 1135012671898681516) (lf 132507057627309) (lf 123158389325902) (lf 882780298318970888))))))
set_option maxRecDepth 524288 in
private def p14874 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x154057440b83b604a20efc4d7056a077c1b781f708ea11dc1db840b07420e8c1444285806a0a12161c2d906a509be11e82fa847f053c1a641df847e0ad40ef82a104de1e643d785390e421f241f482850f860dac1c7832f0d76116413882c306a50a16115835f0f2a0a121afc1e706be00d4275c05b016509be11f81df056a09bc3a7871b0f7e053c0f683690332119421a84eb098e1314248853b08de14f4059811303aa0814377453d80aa016c33a84f98f6613ce19a836b071d13ae0f680c702c509be11f81df054209cc13781e70d7e1d6c1b283e90af109be13987130e6a0d9c0f6803507d20a1c27984f909ea13ac255853d016602c4237845b08ba10cc393836b071e0cd419786490e5a020411e826e8d7f09cc11f82a103321aec01a87ab047e077c15a83d5018e0f2c020886710b2071406880cf09f60e6400a886b08b209043f4826104960ccc4c446bb87d20d940f38579886a11bc29e84f5006a0a1a2a1c32f071d08fe1ea81df043207142a186990d9610d435d86b10af21afc199823f0d860c0c11e89908d7f1a643658435071e0dac20786bf0646265a3cac4f5094d14de00a802a8a6b0efc06844a984ee0d4a0efc3d5056a010402181df0f2910360dc84a883bf085c10c81df03e607d40fb8191037610341b38535101e1c4c35887ab086a01540638035016626dc0b345358c661a3c29a8536901f009c1e588050fd2212c01a80ab04fe15d42bc87f5106e01dc456479580860f5415a8795042e08640f981f503761c6c35b867510e2031c02a8027101e1fd400f80ce90e30f2c3ca454387961ac229cc6bb006a1eba29bc03507d221c224cc13709761262294c29d091e13721e0c3c10a5114c64dd82f685e71444179452f803a08da296c3dd021914ae1cf8397089d14a6011823a869714241a54521813a00aa28fc3c101a914761e080d2852b13340c0429185220d3c14a42138376084a28dc36f08e106260c4807c85cf0dac17344f7921623a407788f6883b13dc48088e501de23ba1e8c3af083a0f4227bc4f711f203ac47544f781e6040c471408d81721982043c08d010d11be232846e89cf064c05444d589ce1352255c4e70955137e29484f6893f14a424f448b89be122a000c521000113d629784f489db14bc27640498a6e0122275c53709d5131629b84c4884f14e421344d98a721362244c539091100b629c802c89e314e427844db8a86136a265c5430995109e2988426872b14b41ca45198a560e521a5c51d0695137628f834a89b714641a544d98a360d2a0eac4db03a9126626e81d4891313640ea404989320122000c4890001122e245800093db0cbc22849e5817a2792180c2290601273e11389ce93a3088c4e849cd84462732086c0c1021909de113827681af02f406b40d5817a0352068c0bd01a1034e05e80d2846f088c11b41578186055a163c229058d033e05e80ce8473088c11c4235844608d227dc22309f526ae0e281f3038d04c6038800c825704ac0ec813091ff0f5c2034179802e05e2473c37d04e6144e1a5851305ed141e29c850685c726ac10842db85c60b6a456c021001922061a585138a2614dc28e44d783e6085a1a6c54309ae0752177c39f0825026604c802a85d70bac1a682ee90ab0dac1c8480b93da202c473809d0056004c008888110aa02ac456423b844608ea47ac3970825239e47f80df11ce03ac47a40df817e037a4f7c18d038d0a3621681dc85170a34145835281c302fc07043b387660f4a4f6c9ed11fe062c47380ed11e927b608088f493d70f5c20549c987ae104a24bc09b139100b624b802c93bb0ef416f89dc82f3027c015417582f2075c0ba445186d60e32049c3b307990226043887701122342043c087012621e2226c0bd0036033a025c04b00d1103e2288399089910362078397081927a629e84b18a5e12c24f3c109026d27961e080d685b70b6c1a949e38852112a4f0c429089d277e0278352899f14dc2674301809e0c0416345098a6e14224eec223002e08ea4edc1a5036a1cda29ac3cb0cd112362468534918f231c4ed88bb01c622c24edc0fb01de22a2463c8ab118e03a445b49d9888a11d221dc04b00d50d0e220843b07510a260fb836f08ee0f5c0374285850a0d0c14449d78d16275623d868c93a70dd423b406f88ea11dc21483b7075101b6036800300dd27460108236939f0f6c13b449d8a6e12724e6c3b30469062e05f818b01c1272e214818d08b10a4e1b882929393012c03e49c7844a08fa27dc3c1004608e2181c42908b108fe181823e84830894120406389f6150c291405f80be018c0064243844a090a4e2c1f7042d270e25689c18a8613ea264c4290891124e24984c8937f07ec23b450f8a86143a280c4a30a49123e2478500895f14e425745178a52145a4dec48d0a2526ee28b852909a526e6267853709fd26de2628537094926d626285370a7526ce24684cf030114fe248853e936307d410949af837a12a24d6c0c101860772054c201015126ae27184a38a72128a261c539098526a6113822906a5269e0a78164934b0c4415e82d093470c441be89a1857a0bda24ac4950a1e0bda36bc20304021b5a054c14f0301019603280a8897f124c25f44bb8a5e12ea25ac5430969267e025800c895307cc1094491892212a24cec39f133701d44ccc07308b1) (q (ReplayFast.packedGroup 6 0x23a4423434f9052208c124882485d30d441a782e8825302f40944a9d83e21ab2078c01d05d503ae07580f0904f209c4be824b131104a606081289233209c41a88e9849220f2413c25704c625ba40dc3c10521040647b891901ce209a075c10101d603bc081881481d7040440e80eb105d2036474881b01c62032474c0f901da23a254dc3290ec50b7619487a6807300e400642c385ba0b0a51cc1f9147124ce2b1813d0afd246e4c2899304ae210a485c13d10e1204e0a188708cff0ee411a402580c200920b6c32b062a0c7c33f416982da05a2083ca3b099103ce079810701d203fc40d4107901a03d447440f39216211c073893281e303c4489891b020e204a078c0f1105203cc41040f181ea03c449e4a99806a10cc0584a9786b60d643ba4153935a054c0ee489388660fa4090486390c6046c47b48678656219a0bfc20502fd219e18f865a889b219c0558892826704f408481328297031c0a5887e877714741dd844d052111d61b9834308e9150621b8540952b12142e14a8b84720baa51bca3715161cca51bc4351529013602681dc831f06340e1404d831e01324bcc3cb12f1274e4d48a3706a5055e4d689d2809b01340ab415d8e4a191c189872a82af10b40ab411d829e07a40848205026e126425b84b9068a128c25784cf016604740ae818089d707a41b184ea952b10cc3924a9383c2059250fc11102c1016602c8a1e891304240f38488952307ac237415b895e12240ad811e8a8307a42a0851e951b26b45468476951f065c0c04a8d87e601ba545c4370fa108fe102823e95130c7404a4a87936e14e2542c19702c106160fe818485ab08ac16a454180b615021a6c3fb08e1044e089834c82c7058c0ea499d8cbe121434545f180b610dc0b241cd8be2129209cc99d082504d609c81cd02690ed61da812a94c30f7c1484a2d945a084228fc1e906c6016c05741a7802601a2011c0230a3d066e0cd86ff034e1cfa0cdc19503361c222a0c9b702c902c61b481f10a8202c2522c1fb14ad11e60fd844506e611e23ceca451509199e333832d064e1e72333c6810646199a522ca4514c12a16522873e95070c6c3c44a35873e1162069c16f146a034a540c077001929fe00c801b02e927a652c89e88fef20143fc80e90fed29f623f868c8f970c9c3e549d386ea274c1f8806e8be3127404a45ef8bde17c40064a3582de0efc0b949e9946a1e42090c1ef024227a42374a7b82a2077253cc4570fa9292652481208003037406d800094ef0d8c02b832705a9297e06c8a5e94eb03f448d454189561502538c1b50aad29b61b18a7090e329b447c8871105129b653680f501fe238a539c36303ca29c602b80ae94df06cc0db865e94db201c074881294d7015c50f401183f203240084a69834606dc3284a6783f2110c20184728203040408280ed12412996124883a8a831504237412783b6049a531c4cb094129860d2865e802300440934a5f834629324d0c3131341297623f86f694ab29543ac4a5b87fe04aa52cc47f14b101be4d4806e94b312143ed4a5787f6274a52ac0d90ded294e11e8319129d29460618152949f042c0ee4a038212280a526c0e11225292e50d8a498962129a4a0c93f08da2502523c37706a529160da819f0ca1290e4ef807c948315bc2b983a88c3b187430f83a882a7054c0064a039406128251fc275021928f610182010db105560aa81dc94770e6422c4a3983ba26b408583a8946f10ac1d44a3588f61e3a514c0c9025505a60b481dc89bf11541d444b389be12ca1dbc1ed076d10161bc8404944b0a9451249e5816e28a229cc1e90a7106260268188884f119c21343f783da0fda058c1f1016108560fb82148a3b008c28e440b804627921fbc36707ed0e2e1b382e307ed0ace1b682b30715101618689a082e307e4205817081630da40584185880a274a0c1c1850396060a26ec1d109b928ce1be82bd1447288c17a47a3865a0cac18e87a294630ef416f8234945f10841ea49d986e607ec4ec43f7806a02c21f6c3ed07ee0ea21dbc2a506b200d4058879514490b961dc83b705c928b626784e494570f6c1a94a2986ba14e2513c079001928961ac89fc87d70fd41f583a8887b10f422183a894470a64510c48f0a2925e64bc88450496261a4f5c41f13d5287e15e831305a1286e0f1813f14352876152875e94370424090428f87f60a3a26dc2bd09b5286615c8a1786de0e4250ac47f0f55284e0dd8218942307dc1094a0f83ee11da506c14102120f9c505c0350241058e2628162835f11ec24187a882cf079c06381af02cd27fe0f6835f087212ac2a089fe895b0d34256811e87770eec0684a09899e07524dac9b502c514fe4ff853f0165281e159836d0721150e1b58542940b053c0cc8162940712d409b4a018212050409049ff87d20d9423749fd84e60a1a4fdc2bd06220bda28cc2b907210006000851893f311541fc83ef075127de1b781fd08ee0fcc03749f588f61d9a35dc1fd0d750e3615a836d071927ce01b800c93e30dbc1c749bb82ca2646249850c920311f43b448eb8ece22b623d876890e3039c48d486b8a1a124c0b3485989561432407c2b9072505fe06c817e8fd30e4c0efc2b903bd1f0e199838e8f3309cc14e4721886610d438746bf8976134235dc36f0af30ff423b41df83be14f60fa82168a73) (ReplayFast.packedGroup 6 0x168421b860e8ad310cc2c84557890e11f42e4454d829e2a3a2a5c2a70f3114fe232836109b1149e23e875a8a43114c1ad406f86de01ba12cc36300b6096200cc019073501be23b83d700dd140605b88a885eb0af41bc82f489bf0db415a839088eb29ec22c4007800e28e2222c00714a1054e0038152887b001c23a441d800e2a02098c0070261101e00384de87db001c4fc43eb800e289a02fc00700bd0f3e00383ea878f001c1f643a9800e10f21d2c00713e50e8600389f68737001c4cf4343800e0d0a144c00705110d6e00383a8801b001c006434f869e0d6c34a83e30d310d6e1f483e50e350d3e38e869b07ce1cd2176c48909c50b9e0f880350a7d05be0ed81d902dd00e6003803885ab0a8c115897a851f215419c418983da29b2072c18903b901ae20e806b01ee03ec071892080d701ac0728a748453093c1348830844f08ac11e82a312d9052e47288ef01da2022035c91301d224f2003c06b000e052c4d4854d06d60c1419c406b80d60e84209422586ba0512105c23d052d01ae243820b00d60e9410c899b044703540e2420b89ae01aa0a2c0b7028901ae03585b504160a3c185837b08fa173411385b104e60a742478527070e02dc2a6854a84170d6c1ac85cd044e16c20a2c3870a02279206ac18d043101ae035822701aa0aa4113847d0bcd01ae03585eb05521742035c06b054a05120dbc055012905164e280d588fa1812035c2e70b61001e00380d50b85001e00380b50a9a155a005c363086e2692003c2d5000e002c0a2820b044e17bc112822304520c942b9803d006a1774035837313b201a4176406b836e002c00382230c1601ac115884c864b07f41fe847285ab03542e181b703ca001c00581450416089c2f78367015e129428482250aae10bc1cd834f06e6182c2ee832505a90e6e06a85c3044a29c21a7c0d50b860d3c0db81e5000e002c0a2820b044e17bc1b380af0946138c1d0839b074a08442c2813f14820d460fe8578869f080c2c24227856e0dd411342598a3e2164168420b81aa101a0dcc2a713f9051630f8a9501ab06e410c858509ae03541d2839b074218740db83cf028a0f1c44540d5874a0e6c1d0861d0b0a002c00380690146035406f83cf028a21c20dcc21909ae002c00381b900d2029410541b98372135c2cd81b70736001c06a80df04b20d3c446888901c6220a1a7c39b074a112c227837307fa283a0dcc21909ae06e212cc223045210bc21a84370c4a148430541b98736001c06b85730b0a166c0db800b01be031c09e88e310fe036403481bb0b4d06de0db83cb0bb906de0db854d04b106de2a68557036e009c2ee41b78bfe15342ab81b7105e01542cd834f0b8606e42d380e1103a03642c2434f8a9a01441a7844506a1101e20386248a9b0e944cd4445844608a4222852186e60bb2112c5210b8608941cd85dd07a60f2c0d988d2844b082c053839b044a088c2ee83d30796236446e824b100914864e2820b043218941cd8007074a029c0de81bb0b36112c07080d5086a1204063853d0ae5120647e88ed01da2042105c20b0bb9101e23f85c286a311fc312434f8c16015c2ab42e7854a16d2147c20b0b59089e1138223051d052e407834f101e052c4f8820b0bc216b424085e6829708641c9820b0736001c0a581bd037603540708075013a176c04d80f306220b9c2eb414b83be0ad415c80410416135c2a683a10736002c003858d00d2035402a814b0ad204ac4e2840684b3001c015420b8416096410c420b84160d44290820b06a20e3c1b583230b75148619485c284170d44112822304b2205c1238521041608344614817902e08341078938902f233410588c085cf088c11482e68a4324ec10788ce84b3001c290825886a30e6c1e9825904460d4411280df102e26240778928902f089411185ff129e255c124894686a3010c1a84615822a21ba1a8c35112ee09244c94351849e09144be42598446089412c83510bff0e6c1e94351904e0954135826112e109664748843044a17fc12c86150632206212cc225044620d412c88e908ae169c21080df0b0a0d4406c881690870e6c1e9832906a1096612c884286a308941118350906b088c112839b106a24641e68846906b0e6c1128835048e299241ac39b044620d4112883104a60f3441b48e991d2276c12382550446094c41b839b15520f324edc9db155323a415c825893b723a411182250736276c4188a6584be0f3441f49db91d2088c112839b04d609841e6897091d3088c112839b1086276c474882693b708941118919108e210c1cd88e985720f32421c225044623a441a883d048a210a474c225044623a4128825d12dd23a6112822312ee092c4c248a980ae21e21a7c39b079909661a7822504460962419c26314c9096612c8831049a20ca12cc259048e20ea1a7c261069d215e2528509059d0d3e112822304ce09544b642e191d20d3a16fc2e105bd193e4ed864f033e195207fc11710ad03d63fb80ff01ea22a2553c057039a29b2552c1f9149e104a04cc0130131220644082fc903308f441e48179032091c40b4aa38cea00d43194aa183ee11ca54fc1f714ad23a6474826304ae250a54ec1e5153927960f489e4871707b41c5492f81f6038c4974101901a040254ec1ed15390096064802485bf0b7c0b948e99292092c4a84351906a))) (q (ReplayFast.packedGroup 6 0xf221cfc21b043a0e7a049c30501250fae23d81de878b09d40064093841a0f2404989f108f6172a049c3c9007a150c23d84150c2217941e283230482024a1e4c7e9041a203c2e342f384420874179420d89be08341e4847f0bed0f2626f820d143212142f94093843608744c4809312dd09b610e821f055609b414d89c109d10f1e1be85d2853f288414f426d843608741e282ab04d90cbe1618470841b1214197820d13e20f1a197c80f041b0f2419a832f04f2086c10e8073138e028451d823511aa08344ae43c9865e0ce41b5851907d6285c15083c887d712141e343c9890a0d9c19786170616086c110821d043e029c2bb8035050613bc28782f88743273c521432f865e0ccc1858485074228641e4434b86960b3a1d0c55b074218321cfc3c504d90b6620983d707b60e7c1b789f1145611c44ef830505b20b1a1e7c1e503520b8c29c43c988fe18441d0855e878f11fc3144259886e09621d0c21b04420d8c02b885708110bce1d082f28753141c16743a78a1e14121d2c53914c615321d0c21f044213620d2c19f034a0664321439d83ee055a1cdc39b00aa016c332439b8c8a015c3874019814206340e24005800a00621adc0050a4101be002806e8073001401c4343800a274a190c00508790a26002841c826300140984129800a101a076c00507d9030e00283ea80bf001402f40c1800a0f3a05fc005078d02f600283a8815300141d240a7800a0e82043c005073501ae0028342807b0014144400d800a0d6a004c00d000b04a40028009073a02fc05e83d3013a01aa004c5a7000b0e7405e80bf0792001450c8005015200f419084871265001627b84cb000a0e741d380c30182021c0e480090afe04f40038562810f030400480ed01820e7405f83a7017a172415c84f3089216dc1c98433014e021a265c0bf017a132c0354005817e001405e84cb10e20304076802b017a02fc438806b014e203a190c3210b7d147628c880f0a030dac19c44f78a7a00f2265c39d07a50bae01a8a4b07ed03062ab80c10b7d007e28e801f05d5120606484448877008421d445d87620ebc238430d800601f2011c02305210bd618682f485cf0d9c173400b80b6002a225c25b1065102605a8a7282b70ec44f140bb83ce056a000c0bb00010f960d28a88879b07f454640a983fa02a21d1c03b14b50ace19987e881db0acc076847b0b910ace07685c482530e8c20940e78326053c54940a987fa04a2034c1e506ce02ba004c009060a203c076400988fe0e9c00480b513321572004c61907ca02a400480690c1e0c441e64069866a0acc076400981520f942d0800500121574034805501cd0f362d084090c1e0af412c40e7873a178c5038627079a0f1443d40a9873a0e9c1f2844b0b4217d41b380a90a7211742ae40a987ca16840d584a1094a132c24e80a90aba039c0db40a98b4206ac03980a90b5111762fa836703ca0e7400280af0a3e0144307833515150f961f281f913590f962bd845d0aba0f940768587040612040cf80730b5112061c58a070be911762bd83e5036a161c101838b09be17d21f2c13f0b0d045e2c288530af2213c08b8850869b04fc10843218ade04fc2c0427d86ea0d320ddc13f071503e61938aa681db11fc2cd40e78aba0c7430c40c1890e11fc31040a3890e28f2022c305067500f606080c3007a07dc0ee403d873a0e9c07c80e7043200f44d681f304fa112c051839d017a06ec076804507a60f7c05f84250ab20c8402a83e4864316b444641bb81461514204846d03760dac021839084fb086404e80e6807b0304061803d03e6077201ec21901ce03e42bd839d074e117422585910146105400280bd064211f42b78a07007a15ac240827d10b602ac441448190ca02ac44640a3800a0024051806884fb02fc071886103be09f4498445d8b1a15d20ddc0bd0b42188402a80b7090103b6076811b023223f2076c85b022e2192073c0f9042e08640f980e701da13dc0dd8591074e11b422e85a1086e183c198845889ef11b42d080550ab903b600280090b2203b403480a508bb02fc05e846d0b421174063880d11ed03b605f80bd08da1684063887f10fa03b43f6448190ea045c43944098ae610d42b440f9935a03e40f984810ac2102409e857c8903039c2c88435081204f42c34409873a02fc05e83c987a621c2073c39d074e112c05f80bd010f1204043891d01ce20aa07cc39d07a626b40f985010432162c07c857b073a0e9c2258435000a00ac2b380a707920f2c3f48997070615ba07cc5a7014e0e741d3844b017e02f406385970b3a0f243f480f9070613da1e4c3a3073a10541e484090b69165e05f80bd0b2d169e002802a8b2f169c47e458b83e616841d1839d0b62029c2c583cb0b6a102420a87e908fa165a2dac0bf017a243c49a80e312b516c606a89aa8b5b229c07788888b4f244407788ec8297052c41080e7122514061ce80bf017a0f4c4634321817e02f445e88cb01c622d207cc597086a1882048c3210a01021e07c80e3103d02060408085011e02443f84081810220b404187f28103021c040889081eb03d43fb88bb01ce22c2189c313154d16762c584350bc50f962d083e50b39166e24286268b23158421a857a8a8b151421a855c8b1b11ec2bd45598ab20f942ae45858af222cc08a88c88af3046c08c88aa8ae7) (q (ReplayFast.packedGroup 6 0x4b209dc47d0f0d04b6029812d0196042c1ad40db801e00b406d876b02760dec1ae832b070e0514292870109460b3c35189d903121db209dc01301b700b406d841108ae0d6c1fa818710ce0a5c06ec1fb088611ca06dc02d1392024c06d84830ef9036e433835906f603361c3852313820d42007c21d0c6e01ec007864c805b121c0164053851a04aa016c457016e18dc326821d001f196432b8547139e0c1c229835301860dcc007865b0906198406082cd075600b43158037019900b61bd8273053a140c25f84fd09e2128c247820506b204240f68035005a04ec0598283144a037406d82cb07c21374029401389061dca008c015002605bc00843238646202a1abc47d0f910d461bd8798864724bc191434b890611f43474323922e03a44aa432188fa120c37c430f840a0e9214dc3af076905d64e4829b0825022e2648174811302243f587fd0116200a184c47d0ee90bd623e877e85e711f437242e988fa1c32169c9b515210b46243848308fa1e4a167ca67059b10441ad42bf878204aa14bc305052d0a6e085812c852f070c46881a58536069414b42ab8daa0664366429b834a06d40d58640852f19340d886fa851b0fbc1fc835a843f10cc16840cd819a04aa10ec47d0cc505b60b687cb0d0d014e029821f043a10c415f8426809f10ac02782c68503100c1f9800c84db120c3c54221829e06642a04063866a1142000c0630001087e031848a843b018c1ca421b86d214e20bfc14f02fd083619d82e882ab055423a41d188fa120c3ec414d83ee266c296828c819f104c55281511469007e0678535003d029650c82d881270b041b98471088228ac1ad4063841a2714184841105ea0294049835b00c60e0c1c282d307da186a031c09308fa0c2417a809300c60a94154826d0419018e04982f506f60d740318093014a0d6c23e83a8814b08340498399072e029423e832b029a07444cd855e83a307dc190414d812602941a58075064502961cc829b014a0bd4049847d06f60d744cd855f016e018a052c0a505360e5c1cc820d01260d740fb8297064210bc05e83b1077a05342c985f906f605144cd8550829b024c1ae821b0442087410f82cd0a0a27040a682f30b1d0536049835d0442086c166850d092607a40a6805b07020aac0e887e708c20592052c309041a0a6c049835d0436087c24182cf014a2a841ef828109de270418740a5872e0c2410681f70642024c241860d043602f41de859f029a016c05b838105561f7c10a855b014a1f92184c09308fa120c314429b86120a6c04984830c010c2614d82a1041a0bd41fa829705fb0ec421242f58c060b4e23e80928537024c1068207055a0a94154847d05350b3e10680930be611f431481f706ea100423b429787ea2a82106c20d01260b3c2d9847d0b96104414b837300d6061c1a8827d07be0fd42b285af06b60a941db85bd07060fb214bc093059e083420885b306f611f42e5821d043e16e41ab82fd070a0b4c14b835b09fe16f44de82f485fb024c1bd835d029a018c2c482a503f6295c2d742d3841a024c05b854900ea01cc51d420d890e024a0c3c37300d611c20a6c22104b1024e049814d0c2617f41be8221043a087c14f82fc829b024c106862308ae16941838305029a1664169860906e628ac035835b05ca11c20a6c093041a188c0a689d90c110536049820d0c4607ec1848305029a0ee42868093041a188c10d83d708e610bc53b83c8829b024c106862303f6115c2d284d5080e0f742c181dd040a053406c8186880f024c106862303f60c2418283b986b602f4239821b043a0ee41d7897512de117c4b842d386c607a40a784370332016c4dd82d2841b024c1068093080e184c04985fd06fa0da42328221043a087c44042d38436088402d82d2880f07c4232809300ea155403d85830b4a081429e857109ae04242cc814f141215321e4c0750aa90f1e02a81b1134d0ea618a861a86470cac1914357863e16e21a5c315063e181a191c31f0aa10c3e300821d043e0bce1bd8296859f121c24185c68557086c110821f06ae0d2a031c21d043e0a5c0318386853716ac2ef826d8b9e2a7c2f2420d88fe17020c1c0d90305024e1368093059e176419182cf041a09b41b1821b04420ea414d420d841a09b4049805700b6154c4d7859485370b3c04982ab09fa17ec10e821f05350b3e1368311041a09b410e82ab043e28cc1b1821b04420be42888507059e015c02d854f135e163a155c2a105560d541c842ab81260aac2ec82a107260c2c106803d0bca11941e382f285570a841c8836d06de0a841c9830b05560c3c1be82a30bee1194179430f86da17a41b7820d04da180c29e82170ada07cc4ff858e8557024c2f682a30bf5083610682ab0b96285c150826d012616f42d5830f043a087c51985b2855709b41b08465041a024c2de85ab061e0aac179439f867227c2155c37d0b6509b6106826d0b66083413685b906d6024c2de85ab0442087410f837d0a32171c155839f0a920c6c511439f84da083427985b884db0f241b58391071e0c2c049839f0bb217ec13681de873f0a841cf83ed8442087410f837d14450e7e110821d05f2145427685d305420e7c0ef43c9807a0f244d785930c22103c21a80930c0e175418c821d048201cc4c685a3014206644b343c9807a1844049833908f6) (ReplayFast.packedGroup 6 0x1a2431a867d05960d9c01a81b909de27040d5866a85370a6c23d8682853711ec31989ff09ae192210fc2bd043d08264de82fa81630bfc090834d0162048417f8a190cc6197432b836708ca1464407865906d60c2c139837d0536196a058c2ff024202c450c83508163048405882ff06561aec15c8209041e0e4c1c8834d06160d541b5847f0c7e1a14344867d057a09cc1be82f70a22145426c84bb03a604da1a6c305101d0cae17f812114320d3450c82b907260e441aa836b06160d5c182847f040618d4344832b0d090d5e317867d0cf200d4084813f11250d0623f868e865f0df426d42ff82420cbc17f812108f60cbe19781770d1d0cbe24281770cc50bfe23f866082ef05dc176c36f13e2082e177841308b20bfc515417786de27c422b8339082627241ed832e80df07ec037412182ee14f431d867302ee0bb4346863105ea04242068647086a082c09042ed938a05da105c13d0c7504861f48365006a04820d5c37d04e60a8c105417782ee1a3423f865e82ef05dc192865f0162083c10481770ce618c4208863b021a00d44f384b7094612bc50d83df030e1a041af864703f607f40aa4177933a1a2c4e289d4816306ac0bb80b105ea10543f482b90722115c28041ab82ee02c40d586bb06820bb433b435188fe19da1a0c177016206ac1a086bb0cc60d942328519101e0dac32c830b060a196c139865d06fa0a6e15e851281db0ae407684550822109414d800c869b11fc31f434182ee02c41a081aa839b14fc0e643418d7611fc31f8143036627bc45f43098cfe273421241ab816205dc0d58519101e0c141b5830b0612195c31686390cda19c43378203065704fc1be82bd13ce0bdc187c51709790c26184847f0c550c261f4847f1532196a176c47f0cad06ae0bb80b11432198c31a863f0cee080c09f8a0307ed05de0bb853d0c7618c433981ab0d1a07bc1f48109027a0d420d5c9c502ed064e1018193029e0bb40db41778ce602c432f8a7d02ee0c9431841778cbe29f431d865f027e080c0bb879d071505de09f8203071606ac06e8646816305dc05886730d1619ec184853d0c610c261b383e7006a0fdc3ca81b8819f00b40674177933a02c6058803d016205dc18486610c6619d41b7863d027e080c175838b07be06ac23b81fb0c910c2624286570c560f9c1b383f7006a129c27a81b90cb105de05380b193ae05dc184830f02ee14f4184847b03be18cc1f4839115460dac05884330d050c3e23d867486131a3c33b83670a7a18d416583f7006a129c27a81b90cf905de0bb847f08f619820bbc68f090a198a060c4830ddd004e05b80cd02ee004c0bb80cd001e0c24060830f03f60ea2187c35d061e0c5c0f082b1090e1c020f0c4870e710306184800f082205dc066837f01ba115418780c1062e061c19b806d03c221e2184c177061106860ce8143145a0682194c4b9099e0682187c4870edd0c2606682cf890e0c22099c6bf02650ac60cb80db81b614e2152c3410929037620884550252030406e41e180aa015c38b41db8352078410840cd890e03320e8c4b513cd06de0f18203069905ae0d481b6819b120c0e881db019a0d64007878b0d5602dc1bc831702d5074624181d103b60334007878b016e0c5c3c583cd06e61e1415e8259019e1c2a0b5c3f7094614940b541db83b6003c0a8c53d02a1076e05b8483019a003c29e82a506f20c5c1ac832907ee128c29281db070d0a963ec86c307d20edc3e2416b82d60e1a0edc2a506ad074606680b705a214f400781d10652076c18b837906b20e1c29284a307ed076e15282b106ad073628882f681b701540e640cd816e0334192800f02ee0cac066841106b20dec22c82cf03f6076c1bc80db0dba1c0c187873a86f70cac1ac8455025203040c380dd03b60de41bd80db854a0e1c29284a301b50dee3818777057a09620edc77906f6076a192c41107fa0c9405e81870852113c1d883bf084a010409540cd816e05dc1ac832b055a0dec15280cc87531164167c411085210b4192810d03b905de007837f138a03544e7830d010e290c1818176842b11f43c641db8e0e0b3c3bc4059887201620bbc37714760cec545415183ee0854072c52d01c9001e0658006817b0c9420880bc800f07e40a881db02ee10fc223800683b7019c14440cb83f2054452780cb0251076621b805882e7076c0ec8172872b06a40ce86fc8027121c00942e586e60b940494385890619821c1c483090e1982099c20501b204ca1c0c4830c790d461fb803514910ca623e84830d95003e007831f88ae0bd610b89ab04310b3e1528224834306840c142cb87c60f9c31a41b1836206da157c32b06520c7c332414593820222029c14500a50ab624382f4852f02d41e74089854a0d42040c08101110a360f483c685030b444f441fd882207ec05e847302df0fd41ad400f890e003c0b7876b05521d720b7c2af143905ae0b58773054a1df20b5c2ad05621daa097c47d0e85036e1fb85390d25003e243800e805b114c0fe8145005a0f34140847308260dcc1ee852b149e05ac097402d828a10440298325077e0d6a007c0db05ea036c18480db001e00b40b7832b06f62a5c1c3852509460fdc141c47d0d5905be007832b005a003c06d8a9705a20dec1c38525094605bc54b853905d105be0968145806e030a096c1f9051a)))) (q (q (ReplayFast.packedGroup 6 0x42c0aa4161862a2a6a0abc1ff009902ee1ba82b704fa05741fd84290176113a0a3c03b07fe206c1d1412d807607e40ba41138152044c03440bd817a02b2089c41f008d043601d812c80470adc01d83ff00460e8a073c14f040a122414a40cf88aa02fc06740dd856e0eea067c291052608b41e2404d8a5a0132016c8451236094c41d4021804208e2000c001030a00b2057ca830ec900b60008325005901a601b8a2880cf019c043402d805a033c000404b861a012a016c0010a7a037405780e70dc61dc403480010e7e1e3c384814f032e1dec13982a705fe00b43c440e7815e039c06e80690d9e1bfc39880b5033a051c03f81c3117d039e057806900fe070c0d48001079a0dcc0368055005a01fc19b816b112102be05780dd864a0002057c069000202bc3c787090ee21dec1b3807b0f120df42a584fd0a0e07643c18373079902be0348001090a074c39883cd016a0dcc12c406980d2000419282ca80d30614000403381ba02ba000c033000201a4057c1fb03fa0ea2056c1fb082201d4195406980020374019c9c5015a00cc03f800100d20fec03980af00ea09f451d89e080d31aa403486b4815b00cc07380ad0002057400080f98582273c19840e7815a0d5400040ad938a02b407387250d9e1c2409f86ff040200cc03a872b0e3e0df44f3830f13f5039e056819b0066039c3c1873f029e044403a878881cf00cc056819b00fe0004208807514760034214827d00d21ec437687b5027e074205dc45d084902b60398033938a00cc00080ad01761aa431880b50d421a5c0b686b9036e1b0205dc0ad0c621a5c35480b500661a8411086bc815b00cc00080ad0e12191c37f80bb0e4a02d437f820103c602bc36783df07f604fc17581da817702d40ce81e301f102b60198001022602b401981c30cbe015439f819700da04343c140ad8066000405680bb0f3a070c073811386e602bc0b683fb0741039e03680b5029e08040f380b10d020fec17280e700b6225426087dd022502ee05a8650815b00cc00080bb0386055c0b081a9015905b6208816f012505860d48a3d0db204fc1c5874d02bb0fec0574157817606a403680550fba055c0c982210de5055e02a806d0ea60436193833d112102ee32880b107f6088434080af8822061a019c9c5015e1aa4384865f035a031c03d87890d52079c000803306aa1e0a057c0af000229bc0f2807b016a18c43238687018e00cc1aa8680815f0724537800108ae0d54036833710ee23440ae816d062201543404095807202ea018c055012a062406d4001800202bc4e2878e8003271405786a900021b8c018873f040a050403a877b0f12279c1be84b9137a055a018c03103f6000403f82cb06ea043453d83d9137d055e3b28049863209ba019c05b086e21ac0054031815e1aa400086e302821c24039873f033608140a789e7136612e2000c0af0d521b8c0a0800103f600c439f820513ce12dc257803302ae1dc2019c1ed141900c605780010ef61b8c35481d500f61dc43c4837d0549000637186a9021205040f6865f0e120154166873f040a065c0a789e7093212dc25c83450692119c23484a30986133c02480b3051a05840be803300620eb400042cd8dc61aa40a0807b0f121dec3b2833b0482294a152c1ed07ce00d42a589c31401074600581110a0a072c0e8428581b21bc2086c10d14f507561ba81fb14f628fc177835300f601dc163835708f106de02a831d07ca0df41588189854a126a0b5c31d02d902b610081e3029e01542a683a5099a133c1a284a30986075450f80ac815f12140b587570d8e1bd4166820303c6067c09c868b016a06dc27184a3015e0624142416b890a1bd436383510f7608bc039868b016a06d40db807b0faa0c74272849d02d61cc2117c1fb02ad02be02a814f015d076e38c83950e9a01540ed814f015e138a088c00b13220b9205dc291045e0022057c4c3094602bc056816102ca0d1408d811101750d5e1f8840102510d4613c82cb090a1b1c0da80b507ee128c27181b70de90b360a3813f0d8d074e2428a7880d30b2c03480b0823b09cc1974069882201cc0348691023a0b34367411d8db201d44e7835106621bca034c073147a104408e86a100ea1ae436089cf04e60df419886bd057a01a434b81fb065501a61b384e700b6133426884a309b212ec03481d3041e04da08ec073023a04fc51e841100ea04344e78a3b13ce003419884b9085a26f40ee81fb0e3e1cac4d18724859b07ec0fe832a823b00d408e835685830b04166435780ea1d544e7818306621d4a1aac411030e0fd4094435189ce298c1af433188220dcc51d8342865704340aa42ff86fa081414e89b903010b960f485f0830713ac42c800a826b050c09a86bf0305039e07389b709d5039e02d80e6859704e4058411d827e047202ec05d00c20022073c43701cd08460a181b304210b0619882c105c90a163e789d90e6109663e781ab857a0c4412c412186fa14a2058c0b1063e04840d582b901620e441b5841506721fa20dcc00b10b20d7a0d5c1ab016204840dc83050fd106e64e281b90a7a271410b854303e611ec14241ab816214f40d54285850a19aa14dc2ef01aa1162142c67d0d1e18d4342864b054e0b2c14241ab816204840d58675007a06e623d8676835706ac1f5839106d60a6a0d5c03d0d1e) (q (ReplayFast.packedGroup 6 0x6760078758832b003c3404193801e1e0a0c6c00f0fa106260078788830f003c3eb4185801e197a0c1c00f0f210606007877082ff003c3b2417d801e1a5a0b5c00f0e3105a6007864682cf003c3924163801e1c220b0c00f0e61057e007873282bb003c343415b801e19420abc00f0d150546007868c829b003c3504147801e1b220a2c00f0d51050600786c68267003c3e0412f801e1d42092c00f0dd9048e00786f4823f003c371410f801e1eea086c00f0ead0406007871e81f3003c3d440d7801e1c42068c00f0dcd033600786ae818b0a3c1c940bb83ca0b8c204400b8016016c286849302cd018e0248062814b2174055888480c7003c039873f00021e4438486e3033610d40708131038200a406c80eb02b6248a026c00f00c501260078049021e0134031c00102ad0136024810f009a02940ff4049890a034405d8049001e11fc3ec87d70d8a0ae403180230f8e103c3e683090f4e1ee421b82d48093003c05d847f009201cc37b81c1019a1d62024c47f01a202ec03980c50eb61f2427384d30a2e01243d540c58572203c04f807101890346242800f017611fc399872f0e6a1a6c15c802300c61c7439483090e2a1c8c1218226819b050c0b440c58152055a05ec00f014e0002054c0a9008d02ee09c800f1432000205bc00f14b9024e188817c811b003c3bd408b856e0252035c109047d00ce0998013832a05fa007c03300260864007401382b2004c0358457038901ae03a8012803f273c1a94013801e0564111800f142603840ac800f138a004c00f847d05b9007e007853d142602740508a3b01a20402007c487001e007c0b5808a803f0dfc0078281003e0dd40ac801304da115c03a838303860694035809300da219c02a820b112101ae20083f106b5007e009800f04da01d4092400f890e00cc00782b7003e01ac208827d07f60bf41ad406b82b2003c0118156803f004c05d8214801f004c007807500260854192807301f2007a007c00f00d5022647b840b128d01ae32e80cd0edd012e0f5806a803f1dbc0a287808027007c06a8012803f00cc0448013003e0bc40a8834b024602dc1ae804a80d704f4063810908ca08140a78195095a11b40b140138906121c009404b862e0ac2009c08d011205ac025801f06f21984385831700260d7411282b105421d041ba801f06ae06ac238818700d602541628a2a811b022400f8483016e0232044c01f0271012e168801f811214f404480d5011205ac00f8013062e01fc178837f006602dc10c80bd1476272c025830d066e238406b887902be22ba00fc089138a022406a801f006611f431f81850c69007e072808901c20864178837f031a02740508377003e0c5408040b9818a0f04530811e8113121c04482f1021a104405c835506e605740a640b982d602e405d80130cb606ac01940b9816e060432d83250176060c05c80350cad04360448379062a04bc01982ad044a0aa40c44089890e022405d810d064a0222086c073011203e401982f102b2050408681e10e7a06e434e410d828e0444352408981ca121c167837905e20ab404484ff03120584086418d80e628d40a6ca3b029906262438900830f120c3c240bd843203544e580bc830b051c32940b9817218aa0c0c0b90c8501261be804882fb0d8410f417b840608420bac36314d502ee52280ba81bb008c06e405986c201620b7c2af0ccd05b601986ce82d7056401940cd84f20332009c07f002505a60bd8a5e81ff05a4431811901fd05a6486861512b105560f380c7140905364e78342828f08140a7837903320c540738181069214c20a2c0330d4e1de41af8145094104460a781990221050636a86df0dc20aac0a78110827709dc523412f890e0872096ca3b07a5049600983828247120c293403980720a42089c251131102f624b80bc818300a400440ad856e051a01dc12502460a42019c487007600cc056812d0d9902b64d780ad027201c40988029022502b609c80ad05e500ce097803300760e0409d80cd018104ee1ce8320825f00cc01d848706fe1b340b58637019a1b6a019c03b0066135c096c9c508fa1b4a019c03b090e1b3401982f2812305044f3403b807604e4048403b812204c4014807301c201d401d848701ca04b429e814d147603441e9847d12161a6a096c07300ea1c1c381870105d203e4382840514420222086c23d04110396098802900e2034e15b8039008d024604880d505e902f61b8820d1485024601d84870116121c01d80910c86033438040918076121c05d82e88117120c385403b890e00ec4d78131005201c403a808b03f2044c0aa408b811602f409c408b80e604c4014852d00ea022c050816902c20384080408b850604bc09e8a5e8077121c045853d0116034c0fc803b0122055201dc08b01a607e40aa808b002600ec15b83a3008e032401540d3801e0434096408b89ae022c1c2809180660872045c16d011607cc206830d01ca021c22280d2811705b4009837f011605ac00982b7019e004c1b8837f061a290c0438275041a0036223843f0019022e009837f02d605b40198013056e024403b8289007211540c680bf052208c41e0843b011502461bf8337061a021c048813a82db135c007816d06fe05aa0b6c0790072030c15b8453017e0a4400b8046819f01dc01c80ce82d708bc14041558826) (ReplayFast.packedGroup 6 0x1d8c185817f014e1da4054839106d61d843af80ad857a09cc1be81cc815300dc01e817f04f2273c18287630616029c3b4836908ca0e241a9875f0576239a053c037007a05fc1b7806b80d61d741c783910616273c15083050ebe0d4c3b1827306fa0aec14e8a2105ed01ae01b8059007b00f426b80d70432064429e80cd000203e423280d501fa039c068403d807a0c140358392807b00f4062806b835e077a02ec4df016100f603a8a13015201ac02e80fd09e600f405381110f3e11ec3d040a980d627144d7871308f61c52035c05d04320284407405d80ba07b44d780d7015203e42328a1303b603f40aa84c100d60342054c46b03ee084c00940a7835e1e9202ec53d0199016626f817e8093281c4fa4037890a00dc0868a17021a00dc02c836f0572043c02487c30cd1012608680590572043c22b80fd033e0174024820703f9016601b810d09e6016415c817680b3043450b8037806e0174024810d00b211fc35987ab140e1e5c0d9838a80df06d405d4059821a080c36b86e9057201ec03980c4806f017450a810d0572029c02c80ad016202a40da8049006e02ea02cc10d0572029c0548363015a012446287e103ca01bc4078309066611fc46087a70f2e1e6c13d832f00b102a623f87a0814f2154086405d80ba050c037c47f0dd500de08686d701da00dc144405d80ba285c086405d821a0ae4374813f0d62029c08682b914290126024810d016a02c450380e8809304341038075009201bc03a82070092017403880c10012043403980fd033e137c279813914760ae440784c907a602a40508a7f089a11fc22d86b30f2e00d443441138f462342086c00108fe03e2081c1af0ecd016e081816900b60652081c05502cd03f6081874b01fa11fc39b4103820628640d440fd835203f401e874a81fb06a40818219082a1fa415c80fd0e8a0e4429e80a109ae0dac34f872107360b9a081c1af0e9103f626f81a881b7022423f811e811303f404481d306d214f40ea80d5036e053c0ac80db086a07ac06382d307d20394092408980fe056406a80db036e10d40f58369051a015426384c3098a124424f85330a7614f4059846f03aa046408d80d1008a0cb404b846304c6022207ec47b006503d60f481e502c5036e0db819902d9004e000801303a2060c0ce81b303c204d2009c00101b605444d7815f002613340ce814f0a7a051c0e881e101c20814244813d0fc5004e0ce801303a1036e00080da80a3014410640db81b6060c0f2807f041607440ce82010341036e000819d0a7a051c26b815f032e07a402a81d1040a039c2a68345099a134425184c3097602cc0ee811513cd02be543828c80b313840bd403380b203f4108810d0066055c057819701b611940738122815f02bc26b80588067048c00080f5006602bc0de82808067056407a8211021a070401980fd8a7a050207ac21900b100b6016811301ea06ec41e40f7843a03dc47d8103121d03de07e80f712b5087649f896b01f6240a10ac86d131609fc4b741fd8e921d9c3cf8201017507d605a80ba83b7035c21a80f882cf015c0b341c980ea018a0ddc113049e211a089c02d01ea0994126883e81eb09a41338112805b00b448d826b04aa261a079c1af016a1d9a042c0f5010a03ca074c1af0cd1023e0dd8979089608a2042c085011e1fbc3fa80e90fd906ee4bc81bb04ba091441f41bb906e09444b8410f83761e9202cc0010501002e0e48773001602c4087803d0f7e076c05781df0fd20e443d7830506d61edc3d9837d00b20e9c4d041db8392135c3b941c98016043c23f81770f7d002e00581c90ee5002e00589af015d0726087800b015e01bc0e4400b82b207f408787730566043c3b984f903b61d3c10981f50d6e28443df843500161eda0edc7b70222076c3d941fd840e0124087833308fe27c43df41db89e6043a0e4c47f0f7d06ee09c81c905e206ec1cf81da837706ec05882b5142e0d020edc47f0fa5072600081da81b700040e4403180620cfc06d4091800207f420a821108f605440ce8281000214f40e88147040a0ca4048421180020354140420b830602d40a84061826201d40308062835f105409c81ae841313cc3b041af835e0824242841502ee22b20d7c001035d082620a829b02720c7a0ffc67f057d07f620a813883bb053c02a8a84807302fc01c41d7828e11fc0a241a388fe0612093c1f903ba054c2408037024d009601b802482eb068c0d24161823e03640d2412783ae049a057c0af0e6a05844e2870a82c305840ba8649015e1cd41b781fd0f861cb20fec1750c92081c178804882eb05d439381bb864e06d405a81e5154d05d60b0817509be1c6a0bac1610da2080c0fe8649015e1cd40da80a70d3202d40dd40af82c211fc38580af06d6077c1c840af82c211fc385836903e202bc39681390c9211ac393843302ea142429d846f0a7a137c1a740af82c202bc09c864900ae0b24036846b081e0c9c2198305114907f62798160815f150c393400f801e02ba0fdc00f0509000600780008163003c05841f3801e28da0cdc00f0335079e0078a6883c7003c53741e1801e29520edc00f14b10766007863083ab003c34841d3801e18ea0e8c00f0ded072600787da8387003c3de41b9801e1eb20dbc00f0db106b600786fe8357003c3a641a9801e1d1a0d2c00f0e7d))) (q (q (ReplayFast.packedGroup 6 0x2502017c00701c2231a011c0910066001c009800106d20124011804d009e02c4025802f028602bc0d2404f809e0122026c049009a013e29e81c8809b02440198049004602c40258007037e066c0098369000200bc070891302c2036405182970359012e00381c5136101260268019812200cc0138007003e086400c82f5007301d4098809d01360c0c0788046806b00740234027857200040248057057200e40248001004e075c15b82a1021211fc046818104e600d2024c0390572000415b8027054201244d78a1301120384025814d02fa10d406c80e91336108421489368097017c027816b009606aa027c273009d017e097804b0201013e0848035827a00d2024c2f50572001a01cc2b9000e004a013c0270572001c0704027808614f415c8049056e02c4013803903ce013c05a8161038e2052027c2b900920adc058802700be00e43fd804f0ff1017e15c8001005e07e410b82b90002015a024c2b9000214f40248057816e047a024c2b90a7a0adc0038057025e06e404681fb028622dc02080a500be039c09980491229015e15c80070a7a015c0b082b900ea01841208189008202a442f88b90156221a02bc2b90a7a01d4098806300d203242118812800f0354003404f8286058201cc53d000d007e000801f00d6014200fc04f0822000400f807f00ae001c09d80b500260adc01c808a80af007c0c98001030601fc027841100ae001c09d82b7064e10cc043803980f2030c22980d3002e00e2043c001061a0cdc08380871149022e0f881e308fe064c189818880d70004039807500e203040278a3501a604ea01bc235006d007e26b801f073a0394035401f80020ddc00f406d9046209407c8828807f28bc120803f012a022c120806d012e027c29b80ef01c6243a036c06d12b5025e49a80f912590256120803f013e14dc0c580f68117252c49380ef130500fe04580c7007e04344b9408b92fe265407c898a806f022c01b883901e6210201bc10f006e25d2045c981131a03f4424406f8a36000202dc14901da054a01fc0c71305001601f800480ab025402a88d901da237202ac12302062352018c0d7023e04f40a2402f81b60742003c07303c6001c017800102a2057c105807b030e0c74018402f86d211ac066800701ea014403780b500f6047c0b1818900aa022c059802f00a201ec0c4831d00ee00240b18055048602340948455031e016c1198097008e00e40d38181024a223a04bc189056e107c0c0833b01520852045c31d086a128425284b5093a1314246809702ca073c0e58137020a118a037c46b00a2001c23f81630436129424e8457014e0622003c0cd0002001c037805108fe02d4000814703a204fc101838b03ea070c0c682b7019d01be0038001153a060c0a2811f0212115c03780770486023422a80b9030202fc04540b9830a062418e83e901720494054833b130902e620f80a90676262a037c18503120c741b48193066e015c04984330a16143428482e7096212ac29d818108aa02cc23780bf056e00bc08c80b901fd001e000806f030a060c232836908ae032c00381890746064c0c080930a0a0474046406f800202dc000847f02a200041018007031a050c037403d8152048401e40dd92d2257c07c8962818f04d4079898e80db03e44a9405b881e016c03681f3112d025646d88d701f2237a028c0cd018e014423f818509ae01aa028c0c7034602c415b805100f2025422980be818f02c426f815080a3074c02884d702d1014629e81d90212031c0ad816d02a207bc232815d016205640a78435033228ec4f1811108b208fc0ca842b09820dc41a9805102c9031e29e815d019a10340ec816901620374063811b027a074a0b6c0b1153e03320b3c05d006502be0b18435015d055e0ab81668253104409441678ffe201407c8800811302240b6415782ae236407e88dc82af04540a088d48237055c08d88f682af055c47c816f100e04540b3416f82ae23e40b788f113ba116c47e416f82ae23e407c89c711e5059e12088f282af090447983b311e203b4517880a806b0fa41b28157096600d2049c0570125055e0f68a0a82ab06cc0ba4035806a0fa4143401f809e007a0a9c9511256038c4844149924a25240718906806f098401b414184c600da09ac25f006d049615180368247096c01b4121863600da08dc319006d045612b8036821f095401b410d84a600da081c24f006d03f6125803681f3092401b40f3848e00da076c245006d03a61e5803680df02d403740e78a5e07fa027c307009d036e06d816c81af05240a181d481a30adc15a80cd812200ca002c005010102ee0b98152815b0b8401b40a9847a00da044c08903a1029e18e81b0811f02840e3406b82de0cf4207806d03e6016c4524027804e00da016c02d006d01660478036809308ac01b403d85f60d1c17c4037807a00dc0248763014e05fc1a688ea809300dc01e817f00920bc4039851d02050126024803d006e029c3b481f102fe016432a864f06261d841b58037007a01ac0bf4059807a00dc3af8037007a05fc02c80a70ed2082418880ac80b300dc01e80590eb9012601b803d02fe029c3b4836908ca01241c6838f07261d741b582a10ec21d7c13980a90ec601d41a680f30ca902a615e8120809300dc01e817f014e1da405480490eb902a601e8037060a) (ReplayFast.packedGroup 5 0x600180008013002408181231131002645080ed1139001e001802d12a9001600580038086003c06880270482273c1ea80df0036001c0018005004213ec009835305ae0212001c02704820f544e48003015a0024018400f945e0904012800f01a2001411a80030032007c018c4191096260c07e898e803f00640688005046a00940018419007d00660688005046a010c056400f81a2001411a800901a2009c47f80bd13d50026001800f007e090420d8008801f105c0014005804e23d2001c04301a2003c27d8025000a01040138003146223d411a8019003d000e5178241001e000c00380d109f6037c01889d1010900c606f8a2f0482003c001800701a213ec04280d1139e0b6c007c027000a090402183d5001d009601389c8800b009c002401f8256045c037847f0d95003e0ab820f0159000e06880250036005c11a823707320e5c00182c7001d00660138019000e007c018400f801e12a2002c01f0009006e00c80248003002c00d8019000100c605a8004805f25144a48103128500a601488a2805b253407c89448053227c07c889a804b0094016802702710096021800a800303140004023869a000200fc1df0001006e4f6800080330cd4000401786660002009c36b000100461c88000801f0e24000400d86da0002005c393000100261e1806d022a05044a1400780ba0002002c001000a01ec3c5807302ce1df403b800904860f54054800b001a0ad4003400d80220162005c01501be03a40a9400781520df40058273024a0a6427f89bd007900160068793000e0012006c2d90001001609c8004800f000447a82ef001a1e4c2a180070f0900361768000800f000423584330892137c18282410726010c01b400582ce1e2c03e877d06fa00143c28093074e27ea002c00106fa0dac4ef80a9007a09c414f4001800a0064000400589ae00060488033004e001c000801f01c201d4098806302aa00a400280470062006c0a580a1007100160148011004900060068001000a02d40284005800e05840c281e7038e0244019802701c229340188045000a003c0238053002a030a007c007034a061408f80d9001e247a008c0170069003600380130046135c0e380910066004c01780c3003e008c033800100a2135c0f1800d010222fc0088030805f008c000801300a2135c0f1800d0226004c01184d7000e071a009c00d012200cc00f8023004e001c03880c100720192006c0070046024401984d7011e0554006801f004e019c45f803103f2049c064848101760b7c085803b04ee0b0a006c023000e135c0478023012200cc26b800702aa007c0098411005e0f4400681710062)) (q (ReplayFast.packedGroup 2 0x14ba003c019013e00ac04c8015001a02c44e3800700120154041800f03160c8c00b805b0246040c482400d801a0042004c009005100664e38058801f003c06e40078006001c01780ed0246254200bc0fb00b5003e00780ed02462592009c017002601cc0964013813e028403980e101d5003e4b0810312b9) (ReplayFast.packedGroup 1 0x800500060f540034001800a002401180008013000c009800a8003000419c4007800e05e40008047003a08ec1cc83010516)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14874 : (runProg 6 (evenMask 217) (s14874,get4 s14874 0) p14874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h14 h20 h60 h64 h72 h78 h79 h80 h88 h100 h103 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u69 := (R u79 (R u72 (R u71 Z328 71) 72) 79)
  have u87 := (R u79 (R u72 (R u71 Z334 71) 72) 79)
  have u11 := (R u75 Z512 75)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s14874 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6784 u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1554 29),Z2777,(R Z4635 u103 103)⟩,⟨⟨Z576,Z7207,Z576,Z576⟩,Z1945,(R u64 Z3279 64),Z5037⟩,⟨⟨(R u20 Z1006 20),Z7516,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u75 Z2219 75),Z3684,Z5599⟩,⟨⟨(R (R Z1383 u11 11) u59 59),Z7751,(R (R Z1383 u11 11) u59 59),(R (R Z1383 u11 11) u59 59)⟩,(R u64 Z2445 64),(R Z4402 u87 87),Z5732⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6818 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u119 Z2872 119),Z4702⟩,⟨⟨(R u75 Z601 75),Z7259,(R u75 Z601 75),(R u75 Z601 75)⟩,Z2030,Z3451,Z5449⟩,⟨⟨Z1119,Z7582,Z1119,Z1119⟩,Z2255,Z3756,(R Z5628 u103 103)⟩,⟨(R u20 Z1421 20),(R u113 Z2516 113),Z4462,(R Z5772 u100 100)⟩⟩,⟨⟨⟨(R u72 (R u71 Z383 71) 72),Z6853,(R u72 (R u71 Z383 71) 72),(R u72 (R u71 Z383 71) 72)⟩,(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),Z2989,Z4979⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7424 u80 80) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2110 109),Z3563,Z5494⟩,⟨⟨Z1205,(R Z7640 u88 88),Z1205,Z1205⟩,(R u45 Z2298 45),Z3879,Z5659⟩,⟨(R (R Z1461 u84 84) u124 124),(R u113 Z2558 113),Z4535,(R Z5818 u103 103)⟩⟩,⟨⟨⟨Z499,Z6968,Z499,Z499⟩,Z1833,(R u64 (R u60 Z3070 60) 64),Z5008⟩,⟨⟨(R (R (R Z986 u67 67) u84 84) u115 115),(R Z7471 u80 80),(R (R (R Z986 u67 67) u84 84) u115 115),(R (R (R Z986 u67 67) u84 84) u115 115)⟩,Z2177,Z3614,(R Z5536 u87 87)⟩,⟨⟨Z1328,Z7691,Z1328,Z1328⟩,(R u45 Z2335 45),Z4318,(R Z5710 u100 100)⟩,⟨(R u29 Z1501 29),Z2744,(R Z4576 u100 100),(R (R Z6303 u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6795,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u64 Z1616 64),Z2782,Z4655⟩,⟨⟨Z580,Z7224,Z580,Z580⟩,Z1950,Z3325,Z5045⟩,⟨⟨(R u29 Z1044 29),Z7533,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u123 (R u75 Z2235 75) 123),Z3710,Z5603⟩,⟨⟨(R u75 Z1389 75),Z7776,(R u75 Z1389 75),(R u75 Z1389 75)⟩,Z2472,Z4427,Z5738⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z6823 u88 88),(R u72 Z178 72),(R u72 Z178 72)⟩,(R u113 (R u65 Z1705 65) 113),(R u123 (R u113 Z2921 113) 123),Z4715⟩,⟨⟨(R Z617 u80 80),(R Z7398 u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z2035,Z3456,Z5459⟩,⟨⟨(R Z1143 u88 88),Z7598,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u60 Z2259 60),Z3763,Z5636⟩,⟨Z1425,(R (R u113 Z2521 113) u115 115),Z4506,(R Z5781 u100 100)⟩⟩,⟨⟨⟨(R (R Z429 u11 11) u13 13),Z6866,(R (R Z429 u11 11) u13 13),(R (R Z429 u11 11) u13 13)⟩,Z1821,(R Z2993 u124 124),Z4987⟩,⟨⟨Z926,(R (R Z7429 u80 80) u88 88),Z926,Z926⟩,Z2136,Z3570,Z5501⟩,⟨⟨(R u20 Z1212 20),(R Z7646 u88 88),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u45 Z2307 45),Z4079,(R Z5668 u100 100)⟩,⟨(R (R Z1465 u84 84) u124 124),(R u20 Z2647 20),Z4546,(R Z5833 u103 103)⟩⟩,⟨⟨⟨(R Z506 u78 78),Z6989,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1837,(R u45 (R u29 Z3125 29) 45),(R Z5017 u100 100)⟩,⟨⟨(R u20 Z993 20),Z7494,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2185,Z3652,(R (R Z5547 u87 87) u100 100)⟩,⟨⟨Z1335,Z7706,Z1335,Z1335⟩,(R u45 (R u14 Z2339 14) 45),(R Z4332 u100 100),(R Z5715 u100 100)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z2754,(R Z4591 u103 103),Z6725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6803,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1627,(R u127 (R u119 Z2815 119) 127),Z4667⟩,⟨⟨Z584,Z7241,Z584,Z584⟩,Z1973,Z3337,(R Z5426 u87 87)⟩,⟨⟨Z1101,Z7554,Z1101,Z1101⟩,(R u60 Z2245 60),Z3718,(R Z5612 u100 100)⟩,⟨⟨Z1413,Z7784,Z1413,Z1413⟩,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4442,Z5745⟩⟩,⟨⟨⟨(R u14 Z255 14),Z6839,(R u14 Z255 14),(R u14 Z255 14)⟩,Z1757,(R u60 Z2949 60),Z4961⟩,⟨⟨(R u14 (R Z695 u13 13) 14),(R Z7405 u80 80),(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,Z2044,Z3531,(R Z5469 u100 100)⟩,⟨⟨(R Z1147 u88 88),Z7609,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2272,Z3835,Z5643⟩,⟨(R u60 Z1429 60),(R u113 Z2550 113),Z4520,Z5797⟩⟩,⟨⟨⟨Z459,(R (R Z6934 u80 80) u88 88),Z459,Z459⟩,Z1825,(R Z2998 u124 124),Z4997⟩,⟨⟨(R Z931 u84 84),(R Z7437 u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2159,Z3577,(R Z5517 u87 87)⟩,⟨⟨(R u93 Z1281 93),(R Z7654 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2322 109),Z4095,(R Z5682 u103 103)⟩,⟨(R u29 Z1479 29),(R (R (R Z2677 u84 84) u100 100) u115 115),(R Z4556 u100 100),Z5845⟩⟩,⟨⟨⟨(R u79 (R u75 Z539 75) 79),Z7022,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,Z1871,(R (R Z3205 u125 125) u128 128),Z5023⟩,⟨⟨(R u20 Z997 20),(R Z7502 u88 88),(R u20 Z997 20),(R u20 Z997 20)⟩,Z2189,Z3672,(R (R Z5561 u87 87) u103 103)⟩,⟨⟨Z1355,Z7735,Z1355,Z1355⟩,(R u109 Z2360 109),Z4351,Z5720⟩,⟨(R u29 (R u14 Z1510 14) 29),Z2768,Z4604,Z6753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6809,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R u64 Z2855 64),Z4686⟩,⟨⟨(R u75 Z593 75),Z7248,(R u75 Z593 75),(R u75 Z593 75)⟩,(R Z1999 u7 7),Z3405,Z5439⟩,⟨⟨Z1111,(R Z7571 u88 88),Z1111,Z1111⟩,(R u60 Z2250 60),Z3733,Z5620⟩,⟨(R u60 Z1417 60),(R u113 Z2508 113),Z4451,(R (R Z5764 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u72 Z286 72),Z6845,(R u72 Z286 72),(R u72 Z286 72)⟩,(R Z1761 u100 100),Z2965,(R Z4970 u87 87)⟩,⟨⟨(R u14 Z793 14),(R Z7414 u80 80),(R u14 Z793 14),(R u14 Z793 14)⟩,(R u72 Z2076 72),Z3539,(R Z5483 u103 103)⟩,⟨⟨(R (R Z1173 u7 7) u55 55),(R Z7633 u88 88),(R (R Z1173 u7 7) u55 55),(R (R Z1173 u7 7) u55 55)⟩,(R (R Z2292 u100 100) u124 124),Z3875,Z5654⟩,⟨Z1440,(R u113 Z2554 113),Z4527,Z5805⟩⟩,⟨⟨⟨Z475,Z6953,Z475,Z475⟩,Z1829,(R (R u123 (R Z3049 u115 115) 123) u124 124),(R Z5004 u103 103)⟩,⟨⟨(R u20 Z941 20),(R Z7447 u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,Z2165,Z3591,(R Z5527 u87 87)⟩,⟨⟨Z1307,(R Z7668 u88 88),Z1307,Z1307⟩,(R u45 Z2331 45),Z4106,Z5700⟩,⟨(R u93 Z1486 93),(R u113 Z2714 113),(R Z4567 u100 100),Z5858⟩⟩,⟨⟨⟨(R u79 (R u75 Z551 75) 79),(R Z7195 u80 80),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,Z1924,(R Z3209 u125 125),(R Z5029 u103 103)⟩,⟨⟨(R u20 Z1001 20),(R Z7506 u88 88),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R (R Z2213 u11 11) u59 59),Z3679,(R Z5582 u87 87)⟩,⟨⟨Z1359,Z7742,Z1359,Z1359⟩,(R u45 Z2383 45),Z4356,(R Z5726 u103 103)⟩,⟨(R u93 Z1531 93),Z2773,(R Z4623 u103 103),(R Z6780 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6786 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1555 29),Z2778,(R Z4643 u103 103)⟩,⟨⟨Z577,Z7212,Z577,Z577⟩,Z1946,(R u64 (R u60 Z3281 60) 64),Z5038⟩,⟨⟨(R u20 Z1007 20),Z7517,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u75 Z2224 75),Z3688,(R Z5600 u103 103)⟩,⟨⟨(R (R Z1384 u11 11) u59 59),Z7754,(R (R Z1384 u11 11) u59 59),(R (R Z1384 u11 11) u59 59)⟩,(R u64 Z2454 64),(R Z4403 u87 87),Z5733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6819 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2878,Z4703⟩,⟨⟨Z605,Z7266,Z605,Z605⟩,Z2031,Z3452,Z5455⟩,⟨⟨Z1127,Z7585,Z1127,Z1127⟩,(R u60 Z2256 60),Z3758,(R Z5630 u103 103)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R u113 Z2517 113),Z4487,(R Z5774 u100 100)⟩⟩,⟨⟨⟨(R u72 (R u71 Z386 71) 72),Z6856,(R u72 (R u71 Z386 71) 72),(R u72 (R u71 Z386 71) 72)⟩,(R (R (R Z1817 u67 67) u103 103) u115 115),Z2990,Z4980⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7425 u80 80) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2115 109),Z3564,Z5495⟩,⟨⟨(R u20 Z1206 20),(R Z7643 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u45 Z2299 45),Z3881,Z5661⟩,⟨(R Z1462 u124 124),Z2628,Z4536,(R Z5819 u103 103)⟩⟩,⟨⟨⟨Z500,(R Z6975 u88 88),Z500,Z500⟩,Z1834,(R u60 (R Z3076 u59 59) 60),Z5010⟩,⟨⟨(R u20 Z990 20),(R Z7489 u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,Z2180,Z3615,(R Z5537 u87 87)⟩,⟨⟨Z1329,Z7697,Z1329,Z1329⟩,(R u45 (R u14 Z2336 14) 45),Z4326,(R Z5711 u100 100)⟩,⟨(R u29 Z1502 29),Z2748,(R Z4582 u100 100),(R Z6403 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6798,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u64 Z1624 64),Z2783,Z4656⟩,⟨⟨Z581,(R Z7232 u88 88),Z581,Z581⟩,Z1957,Z3327,Z5047⟩,⟨⟨(R u93 Z1077 93),Z7546,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2242,Z3712,Z5604⟩,⟨⟨(R u75 Z1394 75),Z7777,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R (R Z2482 u111 111) u128 128),(R Z4430 u100 100),Z5739⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z6826 u88 88),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,Z1723,(R u123 (R u113 Z2933 113) 123),Z4955⟩,⟨⟨(R u14 Z682 14),(R (R Z7399 u80 80) u88 88),(R u14 Z682 14),(R u14 Z682 14)⟩,Z2036,Z3458,Z5460⟩,⟨⟨(R Z1144 u88 88),Z7599,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u60 Z2261 60),Z3773,Z5638⟩,⟨(R u60 Z1426 60),Z2522,(R Z4515 u100 100),(R Z5784 u100 100)⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z6869,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1822,(R Z2994 u124 124),Z4989⟩,⟨⟨Z927,(R (R Z7431 u80 80) u88 88),Z927,Z927⟩,Z2145,Z3572,Z5504⟩,⟨⟨(R u20 Z1214 20),(R Z7647 u88 88),(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u45 (R Z2312 u13 13) 45),Z4080,(R Z5670 u100 100)⟩,⟨(R u29 Z1473 29),(R u60 (R u20 Z2648 20) 60),Z4547,Z5838⟩⟩,⟨⟨⟨(R Z507 u78 78),Z6995,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1838,Z3158,(R Z5019 u100 100)⟩,⟨⟨(R u20 Z994 20),Z7495,(R u20 Z994 20),(R u20 Z994 20)⟩,Z2186,Z3654,(R (R Z5549 u87 87) u100 100)⟩,⟨⟨Z1342,Z7718,Z1342,Z1342⟩,(R u109 Z2356 109),Z4334,(R Z5717 u103 103)⟩,⟨(R u29 Z1507 29),Z2762,(R Z4592 u103 103),(R Z6749 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6806 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1653 u80 80) u88 88) u95 95),(R u119 (R (R (R Z2836 u87 87) u103 103) u115 115) 119),Z4675⟩,⟨⟨Z585,Z7242,Z585,Z585⟩,Z1974,Z3339,Z5432⟩,⟨⟨Z1105,(R Z7567 u88 88),Z1105,Z1105⟩,Z2246,Z3719,(R Z5613 u100 100)⟩,⟨⟨Z1414,Z7797,Z1414,Z1414⟩,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4443,Z5748⟩⟩,⟨⟨⟨(R u14 Z264 14),Z6840,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1758,(R u60 Z2958 60),Z4962⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z7406 u80 80),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,Z2070,Z3533,(R Z5471 u100 100)⟩,⟨⟨(R Z1170 u55 55),Z7612,(R Z1170 u55 55),(R Z1170 u55 55)⟩,Z2275,Z3859,Z5645⟩,⟨(R u60 (R u20 Z1431 20) 60),(R u113 Z2551 113),(R Z4523 u103 103),Z5798⟩⟩,⟨⟨⟨(R u14 Z466 14),(R Z6941 u80 80),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1826,(R u127 (R u123 Z3037 123) 127),Z5000⟩,⟨⟨(R Z932 u84 84),(R Z7438 u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2161,Z3578,(R Z5519 u87 87)⟩,⟨⟨(R u93 Z1286 93),(R Z7655 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4099,Z5688⟩,⟨(R u29 Z1481 29),(R (R (R (R Z2678 u84 84) u100 100) u115 115) u124 124),(R (R Z4559 u100 100) u103 103),Z5848⟩⟩,⟨⟨⟨(R u79 (R u75 Z544 75) 79),(R Z7188 u80 80),(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R u45 Z1873 45),(R (R Z3206 u125 125) u128 128),Z5024⟩,⟨⟨(R u20 Z998 20),(R Z7503 u88 88),(R u20 Z998 20),(R u20 Z998 20)⟩,(R Z2210 u59 59),Z3674,(R Z5567 u87 87)⟩,⟨⟨Z1356,Z7736,Z1356,Z1356⟩,(R u109 Z2361 109),Z4352,Z5721⟩,⟨(R u93 Z1527 93),Z2769,Z4607,Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6811,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u64 Z2858 64),Z4687⟩,⟨⟨(R u75 Z594 75),Z7249,(R u75 Z594 75),(R u75 Z594 75)⟩,(R (R Z2000 u7 7) u55 55),Z3432,Z5441⟩,⟨⟨Z1114,(R Z7572 u88 88),Z1114,Z1114⟩,Z2251,Z3735,Z5621⟩,⟨(R u20 Z1418 20),(R u113 Z2509 113),Z4452,(R (R Z5766 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z6848,(R u72 Z289 72),(R u72 Z289 72)⟩,(R Z1762 u100 100),Z2978,(R Z4974 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7417 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2083,Z3540,(R Z5484 u103 103)⟩,⟨⟨(R (R Z1174 u7 7) u55 55),(R Z7634 u88 88),(R (R Z1174 u7 7) u55 55),(R (R Z1174 u7 7) u55 55)⟩,(R (R Z2293 u100 100) u124 124),Z3876,(R Z5655 u103 103)⟩,⟨Z1445,(R u113 Z2555 113),Z4528,Z5807⟩⟩,⟨⟨⟨(R u14 Z478 14),Z6956,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1830,(R u64 (R u60 Z3063 60) 64),Z5005⟩,⟨⟨Z953,(R Z7453 u80 80),Z953,Z953⟩,Z2171,Z3593,(R Z5533 u87 87)⟩,⟨⟨Z1316,(R Z7673 u88 88),Z1316,Z1316⟩,(R u45 Z2332 45),Z4107,Z5703⟩,⟨(R u93 Z1493 93),(R u119 (R u113 Z2719 113) 119),(R Z4568 u100 100),Z5864⟩⟩,⟨⟨⟨(R u79 (R u75 Z557 75) 79),(R Z7196 u80 80),(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,Z1925,(R u64 (R u60 Z3275 60) 64),(R Z5031 u103 103)⟩,⟨⟨(R u20 Z1002 20),(R Z7507 u88 88),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R (R Z2214 u11 11) u59 59),Z3680,Z5587⟩,⟨⟨Z1360,Z7745,Z1360,Z1360⟩,(R u45 Z2384 45),Z4362,(R Z5727 u103 103)⟩,⟨(R u93 Z1533 93),Z2774,(R Z4627 u103 103),(R (R Z6781 u80 80) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6787 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1564 29),Z2780,(R Z4644 u103 103)⟩,⟨⟨Z578,(R Z7215 u88 88),Z578,Z578⟩,Z1947,(R u64 (R u60 Z3282 60) 64),Z5040⟩,⟨⟨(R u20 Z1008 20),Z7522,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u123 (R u75 Z2225 75) 123),Z3707,Z5601⟩,⟨⟨(R (R Z1385 u11 11) u59 59),Z7769,(R (R Z1385 u11 11) u59 59),(R (R Z1385 u11 11) u59 59)⟩,(R u64 Z2455 64),(R Z4404 u87 87),Z5734⟩⟩,⟨⟨⟨Z87,(R Z6820 u88 88),Z87,Z87⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2892 u88 88) u128 128),Z4704⟩,⟨⟨Z607,Z7275,Z607,Z607⟩,Z2032,Z3454,Z5457⟩,⟨⟨Z1128,Z7591,Z1128,Z1128⟩,Z2257,Z3759,Z5633⟩,⟨(R u60 Z1423 60),(R u113 Z2518 113),Z4495,(R Z5775 u100 100)⟩⟩,⟨⟨⟨(R u72 Z392 72),Z6857,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1819,Z2991,(R Z4981 u100 100)⟩,⟨⟨Z883,(R (R Z7426 u80 80) u88 88),Z883,Z883⟩,(R u109 Z2116 109),Z3566,Z5497⟩,⟨⟨(R u20 Z1208 20),(R Z7644 u88 88),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u45 Z2300 45),Z4070,(R Z5663 u100 100)⟩,⟨(R (R Z1463 u84 84) u124 124),(R u60 Z2645 60),Z4538,(R Z5824 u103 103)⟩⟩,⟨⟨⟨Z501,(R Z6979 u88 88),Z501,Z501⟩,Z1835,(R u45 (R u29 Z3115 29) 45),(R Z5014 u100 100)⟩,⟨⟨(R u20 Z991 20),Z7490,(R u20 Z991 20),(R u20 Z991 20)⟩,Z2183,Z3616,(R Z5540 u87 87)⟩,⟨⟨Z1330,Z7699,Z1330,Z1330⟩,(R u45 Z2337 45),Z4327,(R Z5712 u100 100)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z2749,(R Z4583 u100 100),Z6543⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6799,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u64 Z1625 64),Z2784,Z4659⟩,⟨⟨Z582,(R Z7235 u88 88),Z582,Z582⟩,Z1968,Z3333,Z5049⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z7547,(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,Z2243,Z3715,Z5606⟩,⟨⟨(R u123 (R u75 Z1396 75) 123),Z7779,(R u123 (R u75 Z1396 75) 123),(R u123 (R u75 Z1396 75) 123)⟩,(R (R Z2483 u80 80) u111 111),(R Z4432 u100 100),Z5741⟩⟩,⟨⟨⟨(R (R Z218 u7 7) u13 13),Z6832,(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,Z1755,(R u123 (R u113 Z2934 113) 123),Z4957⟩,⟨⟨(R u14 (R Z692 u13 13) 14),(R Z7403 u80 80),(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,Z2038,Z3527,Z5462⟩,⟨⟨(R Z1145 u88 88),Z7600,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u60 Z2262 60),Z3774,Z5639⟩,⟨(R u20 Z1427 20),(R u49 Z2531 49),(R Z4516 u100 100),(R Z5791 u103 103)⟩⟩,⟨⟨⟨(R u75 (R u65 Z446 65) 75),Z6907,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1823,(R Z2995 u124 124),Z4991⟩,⟨⟨Z928,(R Z7434 u80 80),Z928,Z928⟩,Z2157,Z3574,(R Z5510 u87 87)⟩,⟨⟨Z1254,(R Z7652 u88 88),Z1254,Z1254⟩,(R u109 Z2314 109),(R Z4084 u100 100),Z5675⟩,⟨(R u29 Z1474 29),(R (R (R Z2675 u100 100) u115 115) u124 124),Z4548,Z5841⟩⟩,⟨⟨⟨(R Z508 u78 78),Z7002,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1839,(R u64 Z3169 64),(R Z5021 u103 103)⟩,⟨⟨(R u20 Z995 20),Z7498,(R u20 Z995 20),(R u20 Z995 20)⟩,Z2187,Z3656,(R Z5554 u87 87)⟩,⟨⟨Z1344,Z7733,Z1344,Z1344⟩,(R u109 Z2357 109),(R Z4339 u103 103),Z5718⟩,⟨(R u29 (R u14 Z1508 14) 29),Z2763,Z4599,Z6750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6807,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2840,Z4676⟩,⟨⟨(R Z588 u11 11),Z7243,(R Z588 u11 11),(R Z588 u11 11)⟩,Z1976,Z3341,Z5434⟩,⟨⟨Z1107,(R Z7568 u88 88),Z1107,Z1107⟩,(R u60 Z2248 60),Z3721,(R Z5615 u100 100)⟩,⟨⟨(R u20 Z1415 20),Z7818,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2505 49),Z4447,(R Z5757 u100 100)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z6841,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1759 u100 100),(R u60 Z2959 60),Z4964⟩,⟨⟨(R u14 Z789 14),(R Z7408 u80 80),(R u14 Z789 14),(R u14 Z789 14)⟩,(R u72 Z2071 72),Z3536,Z5476⟩,⟨⟨(R (R Z1171 u7 7) u55 55),Z7618,(R (R Z1171 u7 7) u55 55),(R (R Z1171 u7 7) u55 55)⟩,Z2281,Z3860,Z5648⟩,⟨(R u60 Z1432 60),(R u113 Z2552 113),(R Z4524 u103 103),Z5802⟩⟩,⟨⟨⟨(R u14 Z471 14),Z6951,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1827,(R u127 (R u123 Z3038 123) 127),(R Z5002 u100 100)⟩,⟨⟨(R Z933 u84 84),(R Z7444 u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2162,Z3579,(R Z5521 u87 87)⟩,⟨⟨(R u93 Z1287 93),(R Z7661 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2329,Z4103,Z5693⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R (R Z2679 u84 84) u100 100) u115 115) u124 124),(R Z4563 u100 100),Z5853⟩⟩,⟨⟨⟨(R u79 (R u75 Z545 75) 79),(R (R Z7190 u80 80) u88 88),(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R u109 Z1905 109),(R (R Z3207 u125 125) u128 128),Z5025⟩,⟨⟨(R u20 Z999 20),(R Z7504 u88 88),(R u20 Z999 20),(R u20 Z999 20)⟩,(R Z2211 u11 11),Z3675,(R Z5577 u87 87)⟩,⟨⟨Z1357,Z7738,Z1357,Z1357⟩,(R u109 Z2363 109),Z4354,Z5723⟩,⟨(R u93 Z1528 93),Z2771,Z4614,Z6758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6812,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u119 Z2867 119),Z4694⟩,⟨⟨(R u75 Z599 75),Z7251,(R u75 Z599 75),(R u75 Z599 75)⟩,(R (R Z2001 u7 7) u55 55),Z3434,Z5443⟩,⟨⟨Z1116,(R Z7575 u88 88),Z1116,Z1116⟩,(R u60 Z2252 60),Z3737,Z5623⟩,⟨Z1419,(R u113 Z2510 113),Z4454,(R Z5769 u100 100)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z6849,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1770,Z2979,(R Z4975 u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7420 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2084 45),Z3542,Z5489⟩,⟨⟨(R u20 Z1202 20),(R Z7637 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R (R Z2294 u100 100) u124 124),Z3877,Z5656⟩,⟨Z1451,(R u113 Z2556 113),Z4531,Z5809⟩⟩,⟨⟨⟨Z488,(R Z6959 u88 88),Z488,Z488⟩,Z1831,(R u64 (R u60 Z3064 60) 64),Z5006⟩,⟨⟨Z954,(R Z7455 u80 80),Z954,Z954⟩,Z2174,Z3594,(R (R Z5534 u87 87) u103 103)⟩,⟨⟨Z1321,Z7688,Z1321,Z1321⟩,(R u45 (R u14 Z2333 14) 45),Z4114,(R Z5708 u100 100)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R u119 (R u113 Z2720 113) 119),(R Z4572 u100 100),Z6191⟩⟩,⟨⟨⟨(R u75 (R Z562 u67 67) 75),Z7202,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,Z1940,(R u64 (R u60 Z3276 60) 64),(R Z5034 u103 103)⟩,⟨⟨(R u20 Z1004 20),(R Z7509 u88 88),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R (R Z2215 u11 11) u59 59),Z3682,Z5589⟩,⟨⟨(R Z1381 u11 11),Z7748,(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u45 Z2393 45),(R Z4370 u87 87),(R Z5728 u103 103)⟩,⟨(R u93 Z1535 93),Z2775,(R Z4631 u103 103),(R Z6782 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6794 u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1606,Z2781,Z4651⟩,⟨⟨Z579,Z7218,Z579,Z579⟩,Z1948,(R u64 (R u60 Z3283 60) 64),Z5042⟩,⟨⟨(R u20 Z1009 20),Z7525,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u123 (R u75 Z2231 75) 123),Z3708,Z5602⟩,⟨⟨(R (R Z1386 u11 11) u59 59),Z7770,(R (R Z1386 u11 11) u59 59),(R (R Z1386 u11 11) u59 59)⟩,Z2457,(R Z4414 u87 87),Z5736⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z6822 u88 88),(R u20 Z161 20),(R u20 Z161 20)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2916 u59 59),Z4714⟩,⟨⟨Z611,Z7280,Z611,Z611⟩,Z2033,Z3455,Z5458⟩,⟨⟨(R Z1142 u88 88),Z7592,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u60 Z2258 60),Z3761,Z5634⟩,⟨(R u20 Z1424 20),(R u113 Z2519 113),Z4496,(R Z5777 u100 100)⟩⟩,⟨⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z6863,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,Z1820,Z2992,Z4986⟩,⟨⟨(R u20 Z894 20),(R (R Z7428 u80 80) u88 88),(R u20 Z894 20),(R u20 Z894 20)⟩,Z2133,Z3569,Z5499⟩,⟨⟨Z1210,(R Z7645 u88 88),Z1210,Z1210⟩,(R u45 Z2302 45),Z4077,(R Z5667 u100 100)⟩,⟨(R (R Z1464 u84 84) u124 124),(R u60 (R u20 Z2646 20) 60),Z4539,(R Z5826 u103 103)⟩⟩,⟨⟨⟨Z505,Z6986,Z505,Z505⟩,Z1836,(R u45 (R u29 Z3124 29) 45),(R Z5016 u100 100)⟩,⟨⟨(R u20 Z992 20),Z7493,(R u20 Z992 20),(R u20 Z992 20)⟩,Z2184,Z3620,(R (R Z5546 u87 87) u100 100)⟩,⟨⟨Z1333,Z7702,Z1333,Z1333⟩,(R u45 (R u14 Z2338 14) 45),(R Z4330 u100 100),(R Z5713 u100 100)⟩,⟨(R u29 Z1505 29),Z2750,(R Z4584 u100 100),Z6547⟩⟩⟩,⟨⟨⟨⟨Z35,Z6800,Z35,Z35⟩,(R u64 Z1626 64),Z2786,Z4666⟩,⟨⟨Z583,Z7240,Z583,Z583⟩,Z1971,Z3335,Z5052⟩,⟨⟨Z1095,Z7552,Z1095,Z1095⟩,Z2244,Z3716,(R Z5610 u100 100)⟩,⟨⟨(R u123 (R u75 Z1402 75) 123),Z7782,(R u123 (R u75 Z1402 75) 123),(R u123 (R u75 Z1402 75) 123)⟩,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4439 u103 103),Z5743⟩⟩,⟨⟨⟨Z247,Z6833,Z247,Z247⟩,Z1756,Z2946,(R Z4958 u103 103)⟩,⟨⟨(R u14 (R Z694 u13 13) 14),(R Z7404 u80 80),(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,Z2041,Z3528,(R Z5468 u100 100)⟩,⟨⟨Z1146,Z7606,Z1146,Z1146⟩,Z2269,Z3830,Z5641⟩,⟨(R u60 (R u20 Z1428 20) 60),(R u113 Z2549 113),Z4519,(R Z5792 u103 103)⟩⟩,⟨⟨⟨(R u75 (R u65 Z447 65) 75),(R Z6932 u80 80),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1824,(R Z2996 u124 124),(R Z4992 u100 100)⟩,⟨⟨(R Z930 u84 84),(R Z7435 u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2158,Z3575,(R Z5516 u87 87)⟩,⟨⟨(R u29 Z1255 29),(R Z7653 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2315 109),(R Z4091 u103 103),Z5676⟩,⟨(R u29 Z1477 29),(R (R (R Z2676 u84 84) u115 115) u124 124),(R Z4555 u100 100),Z5843⟩⟩,⟨⟨⟨(R Z511 u78 78),Z7017,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1843,Z3183,Z5022⟩,⟨⟨(R u20 Z996 20),(R Z7501 u88 88),(R u20 Z996 20),(R u20 Z996 20)⟩,Z2188,Z3671,(R Z5555 u87 87)⟩,⟨⟨Z1354,Z7734,Z1354,Z1354⟩,(R u109 Z2358 109),Z4350,Z5719⟩,⟨(R u29 Z1509 29),Z2764,Z4602,Z6751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6808,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R u64 Z2851 64),Z4679⟩,⟨⟨(R Z589 u11 11),Z7245,(R Z589 u11 11),(R Z589 u11 11)⟩,(R Z1998 u55 55),Z3363,Z5438⟩,⟨⟨Z1108,(R Z7570 u88 88),Z1108,Z1108⟩,Z2249,Z3722,Z5618⟩,⟨⟨Z1416,Z7820,Z1416,Z1416⟩,(R u113 Z2507 113),Z4450,(R Z5759 u100 100)⟩⟩,⟨⟨⟨(R u72 Z285 72),Z6842,(R u72 Z285 72),(R u72 Z285 72)⟩,(R Z1760 u100 100),(R u60 Z2962 60),(R Z4968 u87 87)⟩,⟨⟨(R u14 Z790 14),(R (R Z7411 u80 80) u88 88),(R u14 Z790 14),(R u14 Z790 14)⟩,(R u72 Z2072 72),Z3538,Z5477⟩,⟨⟨(R (R Z1172 u7 7) u55 55),Z7620,(R (R Z1172 u7 7) u55 55),(R (R Z1172 u7 7) u55 55)⟩,(R Z2291 u124 124),Z3861,(R Z5653 u100 100)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R u113 Z2553 113),Z4526,Z5803⟩⟩,⟨⟨⟨(R u14 Z472 14),Z6952,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1828,(R u127 (R u123 Z3044 123) 127),Z5003⟩,⟨⟨Z934,(R Z7445 u80 80),Z934,Z934⟩,Z2164,Z3589,(R (R Z5522 u87 87) u100 100)⟩,⟨⟨Z1304,(R Z7667 u88 88),Z1304,Z1304⟩,(R u45 Z2330 45),Z4104,Z5698⟩,⟨(R u93 Z1485 93),(R u119 (R u113 Z2708 113) 119),(R Z4564 u100 100),Z5855⟩⟩,⟨⟨⟨(R u79 (R u75 Z550 75) 79),(R Z7191 u80 80),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,(R (R Z1920 u69 69) u103 103),(R (R Z3208 u125 125) u128 128),Z5027⟩,⟨⟨(R u20 Z1000 20),(R Z7505 u88 88),(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R (R Z2212 u11 11) u59 59),Z3677,(R Z5579 u87 87)⟩,⟨⟨Z1358,Z7741,Z1358,Z1358⟩,(R Z2381 u78 78),Z4355,(R Z5725 u103 103)⟩,⟨(R u93 Z1530 93),Z2772,Z4615,(R Z6779 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6815,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u119 Z2869 119),Z4696⟩,⟨⟨(R u75 Z600 75),Z7257,(R u75 Z600 75),(R u75 Z600 75)⟩,(R (R Z2003 u7 7) u55 55),Z3437,(R Z5444 u100 100)⟩,⟨⟨Z1117,Z7581,Z1117,Z1117⟩,(R u60 Z2254 60),Z3738,(R Z5627 u103 103)⟩,⟨(R u60 Z1420 60),(R u113 Z2515 113),Z4455,(R Z5770 u100 100)⟩⟩,⟨⟨⟨(R u72 (R u71 Z380 71) 72),Z6850,(R u72 (R u71 Z380 71) 72),(R u72 (R u71 Z380 71) 72)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),Z2982,(R Z4977 u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7423 u80 80) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2089 45),Z3543,Z5490⟩,⟨⟨Z1203,(R Z7638 u88 88),Z1203,Z1203⟩,(R u45 Z2297 45),Z3878,Z5658⟩,⟨(R Z1460 u84 84),(R u113 Z2557 113),Z4534,Z5812⟩⟩,⟨⟨⟨Z489,Z6962,Z489,Z489⟩,Z1832,(R u60 Z3066 60),Z5007⟩,⟨⟨(R (R (R (R Z985 u67 67) u84 84) u87 87) u115 115),(R Z7462 u80 80),(R (R (R (R Z985 u67 67) u84 84) u87 87) u115 115),(R (R (R (R Z985 u67 67) u84 84) u87 87) u115 115)⟩,Z2176,Z3613,(R Z5535 u87 87)⟩,⟨⟨Z1327,Z7689,Z1327,Z1327⟩,(R u45 Z2334 45),Z4115,(R (R Z5709 u100 100) u103 103)⟩,⟨Z1500,Z2734,(R Z4575 u100 100),Z6195⟩⟩,⟨⟨⟨Z565,(R Z7203 u88 88),Z565,Z565⟩,Z1943,(R u64 (R u60 Z3277 60) 64),Z5036⟩,⟨⟨(R u20 Z1005 20),Z7514,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u123 Z2218 123),Z3683,Z5593⟩,⟨⟨(R Z1382 u59 59),Z7749,(R Z1382 u59 59),(R Z1382 u59 59)⟩,Z2435,(R Z4378 u87 87),(R Z5730 u103 103)⟩,⟨(R Z1552 u78 78),Z2776,(R Z4632 u103 103),(R Z6783 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14874 ok14874)
